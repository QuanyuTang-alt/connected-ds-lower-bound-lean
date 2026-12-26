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
      unless html.contains s!"ConnectedDS.{name}" do
        error s!"Missing ConnectedDS.{name} from the public API documentation"
    return page
