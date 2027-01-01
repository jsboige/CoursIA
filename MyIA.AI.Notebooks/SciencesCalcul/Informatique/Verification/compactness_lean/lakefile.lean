import Lake
open Lake DSL

package «compactness_lean» where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`autoImplicit, false⟩
  ]

-- Pinned to the same rev as mathlib_examples (toolchain v4.33.0) so the
-- prebuilt Mathlib cache is shared by rev, not by guessing a tag.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "db584cd6d46c92f209a44c0f1c829460d327499d"

@[default_target]
lean_lib «CompactnessLean» where
  -- Convention i18n #4980: glob the FR root + EN sibling (orphan-trap guard).
  globs := #[.submodules `CompactnessLean] -- includes Basic, Basic_en, Section3, Section3_en, MathlibSmoke
