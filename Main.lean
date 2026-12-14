theorem addTwo (n : Nat) : n + 2 = Nat.succ (Nat.succ n) := rfl

def main : IO Unit := IO.println "Hello from Lean!"
