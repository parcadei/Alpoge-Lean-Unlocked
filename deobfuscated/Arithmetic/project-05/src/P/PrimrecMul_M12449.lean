module
public import P.ScaledPowLtFactorial_M65462

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

namespace finite_natural_set_condition

private theorem primrec_add {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x + g x) :=
  Primrec.nat_add.comp hf hg

private theorem primrec_mul_1 {α : Type*} [Primcodable α] {f g : α → ℕ} (hf : Primrec f)
    (hg : Primrec g) : Primrec (fun x => f x * g x) :=
  Primrec.nat_mul.comp hf hg

private theorem primrec_cube {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 3) :=
  (primrec_mul_1 (primrec_mul_1 hf hf) hf).of_eq fun x => by ring

private theorem primrec_square_1 {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x ^ 2) :=
  (primrec_mul_1 hf hf).of_eq fun x => by ring

private theorem primrec_succ {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun x => f x + 1) :=
  primrec_add hf (Primrec.const 1)

end finite_natural_set_condition

open finite_natural_set_condition in
theorem finite_nat_set_condition_holds : finite_natural_set_condition := by
  refine ⟨?_, ?_⟩
  · have h_loc_15793 : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
    have h_loc_13279 : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
    exact primrec_add (primrec_succ h_loc_13279)
      (primrec_mul_1 (Primrec.const 2400)
        (primrec_square_1 (primrec_mul_1 (primrec_succ h_loc_15793) (primrec_cube h_loc_13279))))
  · have h_loc_15793 : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := Primrec.fst
    have hbase : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hshift : Primrec (fun p : ℕ × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    exact primrec_add hshift
      (primrec_mul_1 (Primrec.const 2)
        (primrec_mul_1 (primrec_mul_1 (primrec_succ h_loc_15793) (primrec_cube hshift))
          (primrec_square_1 hbase)))

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
