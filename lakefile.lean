import Lake
open Lake DSL
package «auth-lean» where
  version := v!"0.1.0"
  license := "Apache-2.0"
@[default_target]
lean_lib AuthLean where
  srcDir := "lean"
  roots := #[`AuthLean.Core]
lean_exe auth_parser_test where
  srcDir := "lean"
  root := `Test.Parser
