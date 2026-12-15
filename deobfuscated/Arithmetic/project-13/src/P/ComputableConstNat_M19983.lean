import P.VanishingOfOppositeLinearForms_M23309

section

noncomputable section
namespace w_arith
open translated_modular_norm

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem add_residue_representatives (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem coeff_mul_sub_extremes_mem (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem cartier_operator_pow_sub_pow (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_const_nat (c : ℕ) : Computable fun _ : α => c := Computable.const c

end Calculus

end w_arith
