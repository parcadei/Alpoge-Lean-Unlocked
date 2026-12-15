module
public import P.AddLePowAddSucc_M85490

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open Matrix

variable {A : Type} [Field A]

theorem absolute_value_sign_mul (v : AbsoluteValue A ℝ) {s : ℕ} (σ : Equiv.Perm (Fin s)) (x : A) :
    v (((Equiv.Perm.sign σ : ℤ) : A) * x) = v x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

theorem abs_sum_le_of_nonarchimedean (v : AbsoluteValue A ℝ)
    (wed_100 : ∀ p q : A, v (p + q) ≤ max (v p) (v q)) {ι : Type} (S : Finset ι) (f : ι → A)
    {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i ∈ S, v (f i) ≤ c) : v (∑ i ∈ S, f i) ≤ c := by
  classical
  revert hf
  refine Finset.induction_on S ?_ ?_
  · intro _
    simpa using hc
  · intro i S hi ih hf
    rw [Finset.sum_insert hi]
    exact (wed_100 _ _).trans (max_le (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem number_field_height_condition_holds_2 : number_field_height_condition_6 := by
  intro A _ v s P α a b E hE hα ha hb hP
  rw [Matrix.det_apply']
  have h_loc_5629 : ∀ σ : Equiv.Perm (Fin s),
      v (((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) ≤
        E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
    intro σ
    rw [absolute_value_sign_mul, map_prod]
    calc ∏ i, v (P (σ i) i) ≤ ∏ i, E * α (σ i) * min (a (σ i)) (b i) :=
          Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP _ _
      _ = E ^ s * (∏ i, α (σ i)) * ∏ i, min (a (σ i)) (b i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
          rw [Equiv.prod_comp σ α]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (pow_nonneg hE s) (Finset.prod_nonneg fun i _ => hα i))
          refine le_min ?_ ?_
          · calc ∏ i, min (a (σ i)) (b i) ≤ ∏ i, a (σ i) :=
                  Finset.prod_le_prod₀ (fun i _ => le_min (ha _) (hb _)) fun i _ => min_le_left _ _
              _ = ∏ i, a i := Equiv.prod_comp σ a
          · exact Finset.prod_le_prod₀ (fun i _ => le_min (ha _) (hb _)) fun i _ => min_le_right _ _
  calc v (∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin s), v (((Equiv.Perm.sign σ : ℤ) : A) * ∏ i, P (σ i) i) :=
        v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin s), E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) :=
        Finset.sum_le_sum fun σ _ => h_loc_5629 σ
    _ = (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem matrix_absolute_value_estimate : archimedean_bound_condition_1 := by
  intro A _ v wed_100 s P β hP
  have hβ : ∀ i, 0 ≤ β i := fun i => (v.nonneg _).trans (hP i i)
  rw [Matrix.det_apply']
  refine abs_sum_le_of_nonarchimedean v wed_100 _ _ (Finset.prod_nonneg fun i _ => hβ i) fun σ _ => ?_
  rw [absolute_value_sign_mul, map_prod]
  calc ∏ i, v (P (σ i) i) ≤ ∏ i, β (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => v.nonneg _) fun i _ => hP _ _
    _ = ∏ i, β i := Equiv.prod_comp σ β

end w_arith.Roth_1.Subspace_1
