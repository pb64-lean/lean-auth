import Lake
open Lake DSL
package «lean-auth» where
  version := v!"0.1.0"
  license := "Apache-2.0"
require «lean-common-utils» from git
  "https://github.com/pb64-lean/lean-common-utils.git" @ "1127e3438dcabe2920224714008a75466d5ea123"
@[default_target]
lean_lib LeanAuth where
  srcDir := "lean"
  roots := #[`LeanAuth.Core]
lean_exe auth_parser_test where
  srcDir := "lean"
  root := `Test.Parser
