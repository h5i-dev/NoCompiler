import Lean

/-!
# Paths of files read during elaboration (`elf_file`, `file_tree`, `file_size`)

`resolveFilePath here "PATH"`, for the Lean file `here`:

* absolute → as is;
* `repo:REST` → `REST` relative to the repository root, the nearest ancestor directory of `here`
  that contains `lean/lakefile.toml` (an error if there is none). A checked-in file names its input
  independently of its own depth (`file_tree "repo:benchmarks/optimization/person/elf/person-orig.elf" 17`);
* otherwise → relative to the directory of `here` (generated instances next to their ELF files).

Only the elaborator reads the file; the kernel checks the literal it produces.
-/
namespace NoCompiler.Deployment

/-- The nearest ancestor of `dir` (itself included) containing `lean/lakefile.toml`. -/
partial def repoRoot (dir : System.FilePath) : IO (Option System.FilePath) := do
  if ← (dir / "lean" / "lakefile.toml").pathExists then return some dir
  match dir.parent with
  | some p => if p == dir then return none else repoRoot p
  | none => return none

def resolveFilePath (here : System.FilePath) (file : String) : IO System.FilePath := do
  let given := System.FilePath.mk file
  if given.isAbsolute then return given
  let dir := here.parent.getD "."
  if file.startsWith "repo:" then
    let rest := (file.drop 5).toString
    let start ← IO.FS.realPath (if dir.toString.isEmpty then "." else dir)
    match ← repoRoot start with
    | some root => return root / rest
    | none => throw <| IO.userError s!"{file}: no ancestor of {start} contains lean/lakefile.toml"
  return dir / given

open Lean Elab Term in
/-- `resolveFilePath` for the Lean file being elaborated. -/
def elabFilePath (file : String) : TermElabM System.FilePath := do
  resolveFilePath (System.FilePath.mk (← getFileName)) file

end NoCompiler.Deployment
