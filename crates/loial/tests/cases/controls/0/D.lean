module
public section
private def secret := 1
def hidden := 1
namespace N
scoped syntax "foo%" : term
scoped macro_rules | `(foo%) => `(1)
end N
