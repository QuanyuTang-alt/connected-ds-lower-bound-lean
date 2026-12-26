#!/usr/bin/env python3
"""Check source requirements and configure the Linux CI archive before builds.

Scanner functions follow PalomarSubmission/scripts/source_requirements.py.
Full Palomar verification is still required.
"""
import os
import re
from pathlib import Path

COMMENT_MARKER = re.compile(r"/-|-/")
# Lean 4 Init/Meta/Defs.lean identifier characters; Python Unicode classes
# are broader. A qualified identifier also continues across a dot.
ID_LETTER_LIKE = (
    r"\u03b1-\u03ba\u03bc-\u03c9\u0391-\u039f\u03a1-\u03a2\u03a4-\u03a9"
    r"\u03ca-\u03fb\u1f00-\u1ffe\u2100-\u214f\U0001d49c-\U0001d59f"
    r"\u00c0-\u00d6\u00d8-\u00f6\u00f8-\u017f"
)
ID_FIRST = rf"A-Za-z_{ID_LETTER_LIKE}"
ID_REST = rf"{ID_FIRST}0-9'!?\u2080-\u2089\u2090-\u209c\u1d62-\u1d6a\u2c7c"
IDENTIFIER_CONTINUATION = re.compile(rf"[{ID_REST}]|\.[{ID_FIRST}«]")


def has_module_header(text: str) -> bool:
    """Recognize the initial marker, without confusing comments with headers.

    Documentation comments are commands, not header whitespace. Do not strip a
    BOM or arbitrary Unicode whitespace: Lean's header parser does not either.
    This cheap check precedes installation; execute confirms with --deps-json.
    """
    index = 0
    while index < len(text):
        if text[index] in " \r\n":
            index += 1
        elif text.startswith("--", index):
            end = text.find("\n", index + 2)
            index = len(text) if end < 0 else end + 1
        elif text.startswith("/-", index) and not text.startswith(("/--", "/-!"), index):
            # Lean consumes the character after the plain opener before
            # scanning its body (unlike nested openers). Match its parser.
            index += 3
            depth = 1
            while depth:
                marker = COMMENT_MARKER.search(text, index)
                if marker is None:
                    break
                depth += 1 if marker.group() == "/-" else -1
                index = marker.end()
            if depth:
                return False
        else:
            return text.startswith("module", index) and (
                IDENTIFIER_CONTINUATION.match(text, index + 6) is None
            )
    return False


def physical_lines(text: str) -> int:
    """LF/CRLF lines; an unterminated final line counts, a final LF adds none."""
    return text.count("\n") + int(bool(text) and not text.endswith("\n"))


def lean_source_files(root: Path) -> list[Path]:
    """Lean source paths, including contained projects and symlinks to reject.

    Lake configuration shares the line cap, but is exempt from module headers.
    Never traverse symlinks or Git internals.
    """
    files = []
    for directory, subdirectories, names in os.walk(root, followlinks=False):
        subdirectories[:] = sorted(
            name for name in subdirectories
            if name not in {".git", ".lake"} and not (Path(directory) / name).is_symlink()
        )
        for name in sorted(names):
            path = Path(directory) / name
            if name.endswith(".lean") and (path.is_symlink() or path.is_file()):
                files.append(path)
    return files


def configure_ci_archive() -> None:
    """Keep the second, GitHub-specific cache small on hosted Linux runners."""
    if (os.getenv("GITHUB_ACTIONS") != "true" or os.getenv("RUNNER_OS") != "Linux"
            or os.getenv("GITHUB_JOB") not in {"build", "docs", "comparator"}
            or os.getenv("TAR_OPTIONS")):
        return
    # lean-action gets the pinned dependencies from Mathlib's cache. Packing
    # them all again with GNU tar exhausts the disk on standard runners.
    # Keep the local files in place for Lake, Comparator and doc-gen4.
    print("Excluding .lake/packages from the GitHub Actions tar archive.")
    with Path(os.environ["GITHUB_ENV"]).open("a", encoding="utf-8") as env:
        env.write("TAR_OPTIONS=--exclude=.lake/packages\n")
        if (os.getenv("GITHUB_JOB") == "comparator"
                and os.getenv("RUNNER_ENVIRONMENT") == "github-hosted"
                and os.getenv("RUNNER_TEMP") and not os.getenv("MATHLIB_CACHE_DIR")):
            # Give this job its own fresh download directory. The archives
            # there are dispensable once the extracted files are in .lake.
            cache = Path(os.environ["RUNNER_TEMP"]) / "connected-ds-archives"
            cache.mkdir(mode=0o700)
            env.write(f"MATHLIB_CACHE_DIR={cache}\n")


def main() -> int:
    root = Path(__file__).resolve().parents[1]
    failed = False
    for path in lean_source_files(root):
        relative = path.relative_to(root)
        if path.is_symlink():
            print(f"{relative}: must be a regular Lean file, not a symbolic link")
            failed = True
            continue
        try:
            text = path.read_bytes().decode("utf-8")
        except UnicodeDecodeError:
            print(f"{relative}: source is not valid UTF-8")
            failed = True
            continue
        if path.name != "lakefile.lean" and not has_module_header(text):
            print(f"{relative}: must use the module header keyword")
            failed = True
        if physical_lines(text) > 10_000:
            print(f"{relative}: exceeds 10,000 lines; split into smaller modules")
            failed = True
    if not failed:
        configure_ci_archive()
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
