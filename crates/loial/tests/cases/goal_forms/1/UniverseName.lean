theorem t.{v} : PUnit.{v} = PUnit.{v} ∧ 1 = 1 :=
  ⟨rfl, by
    show (fun (_ : PUnit.{u}) => 1) ⟨⟩ = 1
    exact (rfl : 1 = 1)⟩
