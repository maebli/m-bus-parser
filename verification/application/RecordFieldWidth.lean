namespace RecordFieldWidth

def variableSize (n : Nat) : Option Nat :=
  if n < 192 then some (n + 1)
  else if n / 16 = 12 ∨ n / 16 = 13 then
    if n % 16 < 10 then some (n % 16 + 1) else none
  else if n / 16 = 14 then some (n % 16 + 1)
  else if n ≥ 240 ∧ n ≤ 244 then some (17 + 4 * (n % 16))
  else if n = 245 then some 49 else if n = 246 then some 65 else none

end RecordFieldWidth
