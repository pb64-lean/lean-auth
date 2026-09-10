#!/usr/bin/env bash
set -euo pipefail
integration_dir=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
workspace_dir=$(cd "$integration_dir/../../.." && pwd)
cd "$integration_dir"
for repo in lean-auth http-lean rules_lean grpc-lean http2-lean tls13-lean; do
  git -C "$workspace_dir/$repo" rev-parse --show-toplevel
  git -C "$workspace_dir/$repo" rev-parse --verify HEAD
  git -C "$workspace_dir/$repo" status --short
done
bazel mod graph --lockfile_mode=error >/dev/null
bazel test //... --jobs=4 --lockfile_mode=error \
  --override_module="lean-auth=$workspace_dir/lean-auth" \
  --override_module="http-lean=$workspace_dir/http-lean" \
  --override_module="rules_lean=$workspace_dir/rules_lean" \
  --override_module="rules_lean_grpc=$workspace_dir/grpc-lean" \
  --override_module="http2-lean=$workspace_dir/http2-lean" \
  --override_module="tls13-lean=$workspace_dir/tls13-lean" \
  --override_module="grpc_lean_protobuf=$workspace_dir/grpc-lean/third_party/Lean-zh/protobuf" \
  --override_module="grpc_lean_protobuf_binary=$workspace_dir/grpc-lean/third_party/Lean-zh/binary" \
  --test_output=errors
bazel run //:network_test --jobs=4 --lockfile_mode=error -- \
  "$workspace_dir/tls13-lean/Test/Fixtures/Identity/root.pem" \
  "$workspace_dir/tls13-lean/Test/Fixtures/Identity/server.pem" \
  "$workspace_dir/tls13-lean/Test/Fixtures/Identity/server-key.der"
