import Lake
open Lake DSL System

-- The Palomar starter workflow calls this package facet by name.
package PalomarTemplate

/-- Use doc-gen4's single-module interface to index the actual compiled
Challenge. Generating a second copy of thousands of imported Mathlib pages
would exceed the documentation job's time and space limits. -/
package_facet docs (pkg) : FilePath := do
  Job.async do
    let out := (← IO.currentDir) / pkg.buildDir
    let api := pkg.dir / "api"
    let run := fun (args : Array String) => proc {cmd := "lake", args, cwd := some api}
    let generate := fun (args : Array String) =>
      run (#["exe", "doc-gen4"] ++ args)
    let sha ← captureProc {cmd := "git", args := #["rev-parse", "HEAD"]}
    let repo := (← IO.getEnv "GITHUB_REPOSITORY").getD "QuanyuTang-alt/connected-ds-lower-bound-lean"
    let src := s!"https://github.com/{repo}/blob/{sha}/Challenge.lean"
    IO.FS.createDirAll out
    run #["build", "Challenge", "doc-gen4"]
    generate #["bibPrepass", "--build", out.toString, "--none"]
    generate #["single", "--build", out.toString, "Challenge", "api-docs.db", src]
    generate #["fromDb", "--build", out.toString, (out / "api-docs.db").toString]
    let page := out / "doc" / "Challenge.html"
    let html ← IO.FS.readFile page
    for name in ["adjPoly", "IsDS", "isoSetoid", "count", "main"] do
      unless html.contains s!"id=\"ConnectedDS.{name}\"" do
        error s!"Missing ConnectedDS.{name} from the public API documentation"
    -- Imported modules live outside this single-module index. Link to their
    -- sources at the Lean commit and matching Mathlib release used here.
    let mut linked := html.replace "href=\"./Init.html\""
      s!"href=\"https://github.com/leanprover/lean4/blob/{Lean.githash}/src/Init.lean\""
    let challenge ← IO.FS.readFile (pkg.dir / ".." / "Challenge.lean")
    for line in challenge.splitOn "\n" do
      if let ["public", "import", name] := line.trimAscii.copy.splitOn " " then
        if name.startsWith "Mathlib." then
          let mod := name.replace "." "/"
          let base := s!"https://github.com/leanprover-community/mathlib4/blob/v{Lean.versionString}"
          linked := linked.replace s!"href=\"./{mod}.html\"" s!"href=\"{base}/{mod}.lean\""
    if linked.contains "href=\"./Mathlib/" || linked.contains "href=\"./Init.html\"" then
      error "Unresolved dependency link in the API documentation"
    IO.FS.writeFile page linked
    let index := out / "doc" / "index.html"
    let home ← IO.FS.readFile index
    let intro := "<h1>Logarithmic asymptotics for the number of graphs determined by their spectrum</h1>" ++
      "<p>Quanyu Tang and Wei Wang · " ++
      "<a href=\"https://hexagonmath.org/2612.08567v1\">Hexagon 2612.08567v1</a></p>" ++
      "<p><a href=\"https://hexagonmath.org/pdf/2612.08567v1#page=2\">Theorem 1 in the paper</a> · " ++
      "<a href=\"./Challenge.html#ConnectedDS.main\">Theorem 1 in Lean</a> · " ++
      "<a href=\"./Challenge.html\">Definitions and statement</a></p>"
    IO.FS.writeFile index (home.replace "<h1> Welcome to the documentation page </h1>" intro)
    return page
