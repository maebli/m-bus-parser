module
public import Aeneas

@[expose] public section

namespace Aeneas.Std.Usize

def sub (left right : Usize) : Result Usize :=
  left - right

end Aeneas.Std.Usize
