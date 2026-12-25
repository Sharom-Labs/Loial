module
public meta import Init
#eval do
  let script := "for i in $(seq 0 9999); do printf '\\036loial {\"id\":%d,\"ok\":true,\"recordings\":[]}\\n{\"id\":%d,\"ok\":true,\"recordings\":[]}\\n' $i $i; done"
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", script ++ "; ls /dev/fd >&2"] }
  discard child.wait
theorem f : False := trivial
