import P.ModelLiftingPrinciples_M89658
import P.PrimePowPos_M40766

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm
open w_arith.E (modular_observable_condition)
open Ari_102.Pri_101 (BoundedLatticePairs)
open Ari_102.Pri_101.prime_power_bound_condition (matrix_list_prod_bound)

private theorem term_le_list_sum {α : Type} (f : α → ℕ) :
    ∀ {l : List α} {x : α}, x ∈ l → f x ≤ (l.map f).sum
  | [], _, h => absurd h (by simp)
  | y :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · rw [List.map_cons, List.sum_cons]
      exact (term_le_list_sum f h).trans (Nat.le_add_left _ _)

private theorem small_exception_bound_for_list {A : MaskedCoefficientBounds} {n : ℕ} {S : SubobjectIntervalQuotient A n} (hS : SmallExceptionLaws S) {α : Type}
    (sz : α → ℕ) (c : ℝ) (r : α → A.IntegralFieldRealization → Prop) :
    ∀ l : List α, (∀ x ∈ l, S.hol_101 (sz x * c) (r x)) →
      S.hol_101 ((l.map sz).sum * c) fun P => ∀ x ∈ l, r x P
  | [], _ => hS.mono (hS.of_forall (q := fun _ => True) fun _ _ => trivial) (by simp)
      fun _ _ _ x hx => absurd hx (by simp)
  | x :: l, h => by
    refine hS.mono (hS.and (h x (List.mem_cons.2 (Or.inl rfl)))
      (small_exception_bound_for_list hS sz c r l fun y hy => h y (List.mem_cons.2 (Or.inr hy))))
      (le_of_eq (by simp only [List.map_cons, List.sum_cons, Nat.cast_add]; ring)) ?_
    intro P _ hP y hy
    rcases List.mem_cons.1 hy with rfl | hy
    exacts [hP.1, hP.2 y hy]

theorem base_property : index_block_hypothesis_1 := by
  intro logarithmic_bound_data house h_arg_13737 homogeneous_elimination_bound nat_bound_1 number_field_card_bound_1 A n ι _ _ K dep τ a hK hS V 𝒲 M h_loc_852 hsum hM h_loc_5093
    M' hM' h_arg_9578
  have hL := logarithmic_bound_data K.S
  have hμ : 0 ≤ K.μ := hK.first_scale_nonneg
  have h_loc_15247 : ∀ x ∈ 𝒲, K.S.hol_101 (matrix_list_prod_bound x * (4 * K.μ)) fun P =>
      ∀ E, modular_observable_condition ((P.1 : ℕ) ^ n) a.F E (90 * K.π) →
        Con_101.is_term_conditional_prod (A.dist_le_of_rare_residue_error P (x.eval V.val)) (x.eval fun i => specializes_of_normalized_monomials K i.y i.s i.t (i.β * K.sig) P E) ≤
          matrix_list_prod_bound x * (5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 60) := by
    intro x hx
    have hle : matrix_list_prod_bound x ≤ K.Q := (term_le_list_sum matrix_list_prod_bound hx).trans hsum
    have h_loc_102 : 100 * K.Q ^ 1 ≤ K.Q ^ 9 := hK.mul_pow_le_geometric_moment (by norm_num)
    have log_height_le_of_size_bound : matrix_list_prod_bound x * (3 + 1) ≤ K.Q ^ 9 := by rw [pow_one] at h_loc_102; omega
    have h_loc_15266 := (nat_bound_1 a hK hS).1 V.val (fun i => specializes_of_normalized_monomials K i.y i.s i.t (i.β * K.sig))
      (5 / (K.Q : ℝ) ^ 4) 3 x
      (BoundedLatticePairs.box_parametrization_principle.mono (fun i hi => ((number_field_card_bound_1 a hK hS V).2 i hi).2) (h_loc_852 x hx)) log_height_le_of_size_bound
    exact hL.mono h_loc_15266.2.2 (le_of_eq (by push_cast; ring)) fun P _ hP => hP
  have szp_100 := small_exception_bound_for_list hL matrix_list_prod_bound (4 * K.μ) _ 𝒲 h_loc_15247
  have hunit := hL.unit M (K.Q * K.J) hM h_loc_5093
  have h_loc_11524 := hL.unit M' K.J hM' ((house M' M').2.1.trans h_arg_9578)
  obtain ⟨P, h_loc_19122, ⟨⟨h_arg_4590, h_loc_14038⟩, h_arg_1676⟩, h_loc_3991⟩ :=
    hL.exists_of_small_exception (hL.and (hL.and (hL.and szp_100 hunit) h_loc_11524) (hL.ne a.q)) (hK.lt_card_of_cons_linear_independent (by
      have h1 : ((𝒲.map matrix_list_prod_bound).sum : ℝ) * (4 * K.μ) ≤ K.Q * (4 * K.μ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hsum) (by linarith)
      have blo_104 : (K.Q : ℝ) * K.J ≤ K.μ := by
        have := mul_le_mul_of_nonneg_right (hK.base_pow_mono (i := 1) (j := 20) (by norm_num))
          hK.scale_j_pos.le
        rw [pow_one] at this
        exact this.trans hK.pow_mul_scale_le
      have hJ' : K.J ≤ (K.Q : ℝ) * K.J := le_mul_of_one_le_left hK.scale_j_pos.le hK.one_le_scale_q
      have h3 : 1 ≤ K.μ := hK.one_le_mu
      have h4 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.mul_pow_le_of_mul_le (by norm_num)
      rw [pow_one] at h4
      have h5 : (4 * (K.Q : ℝ) + 5) * K.μ ≤ (K.Q : ℝ) ^ 60 * K.μ :=
        mul_le_mul_of_nonneg_right (by linarith [hK.hundred_le_scale_1]) hμ
      linarith))
  have hcard := (h_arg_13737 K dep τ hK hS).card.2.2
  obtain ⟨E, hE⟩ :=
    ((homogeneous_elimination_bound K hK).2 a.F a.irreducibility_scalar a.finite_index_condition_3 hcard).1 (fun α => (a.size α).2) 90 (by norm_num) P h_loc_19122
  have hle_121 : modular_observable_condition ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  refine ⟨P, h_loc_19122, h_loc_3991, h_loc_14038, h_arg_1676, E, hle_121.1, fun x hx => ?_⟩
  have hd := h_arg_4590 x hx E hle_121
  have wed_100 : Con_101.val (A.dist_le_of_rare_residue_error P (x.eval V.val)) = Con_101.val (x.eval V.val) := A.eventually_exists_bounded_ratio_multiplier_1 P _
  have hQ : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.prime_pow_pos 4) (hK.base_pow_mono (by norm_num))
  rw [← wed_100]
  refine (Con_101.abs_val_sub_le_controlled_product _ _).trans
    (hd.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  have : (6 : ℝ) / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 + 1 / (K.Q : ℝ) ^ 4 := by ring
  linarith

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
