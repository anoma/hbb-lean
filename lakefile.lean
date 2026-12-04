import Lake
open Lake DSL

package "ModalDistribution" where
  version := v!"0.1.0"
  keywords := #["math"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩,
    ⟨`weak.linter.unnecessarySimpa, true⟩, -- Warn about unnecessary use of simp
  ]

require axiomAudit from git
  "https://github.com/leanprover-community/axiom-audit" @ "0b885d88a69982cd76990b502742690b80b1a685"

@[default_target]
lean_lib «ModalDistribution» where
  -- add any library configuration options here

/-- Run the style linter -/
@[lint_driver]
lean_exe «lint-style» where
  srcDir := "scripts"
  supportInterpreter := true
