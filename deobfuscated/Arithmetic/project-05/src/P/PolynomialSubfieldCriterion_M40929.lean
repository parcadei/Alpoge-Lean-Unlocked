module
public import P.AevalPairMem_M32837

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open MvPolynomial MvPolynomialEvaluation_1

theorem polynomial_subfield_criterion_1 : number_field_extension_condition_126 := by
  intro hC hT hG hM X b s d K 𝒟 ζ x S 𝒯 L _ Γ w hΓ hw hζ hζ' hx
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap (extension_index_2 s) K).injective
  have inv : ∀ φ {a c}, 𝒯.theta_coordinate_products (false, φ) = a → (a, c) ∈ Γ → w (false, φ) = c ∧ c ≠ 0 ∧ (a⁻¹, c⁻¹) ∈ Γ := by
    rintro φ _ c rfl h
    have h1 : ((𝒯.theta_coordinate_products (false, φ))⁻¹, w (true, φ)) ∈ Γ := (hw (true, φ)).2
    have h2 : (𝒯.theta_coordinate_products (false, φ) * (𝒯.theta_coordinate_products (false, φ))⁻¹, c * w (true, φ)) ∈ Γ := Γ.mul_mem h h1
    rw [mul_inv_cancel₀ (hw _).1] at h2
    have h3 := graph_right_unique hΓ h2 Γ.one_mem
    exact ⟨graph_right_unique hΓ (hw _).2 h, left_ne_zero_of_mul_eq_one h3, eq_inv_of_mul_eq_one_right h3 ▸ h1⟩
  have dependent_pair_germ_bound : (ζ, w canonical_frame_family) ∈ Γ := (hw canonical_frame_family).2
  have base_bound_of_witness : ∀ i, (x i, w (coordinate_frame i)) ∈ Γ := fun i => (hw (coordinate_frame i)).2
  have reindex_sigma_of_admissible := fun i => inv (.inr (.inr (.inr (.inl (i, false))))) rfl (base_bound_of_witness i)
  have h_loc_2788 := fun i => inv (.inr (.inr (.inr (.inl (i, true))))) (a := 1 - x i) (c := 1 - w (coordinate_frame i)) rfl
    (Γ.sub_mem Γ.one_mem (base_bound_of_witness i))
  have eg : ∀ i j, ∃ c, (𝒟.D j (x i), c) ∈ Γ := fun i j => by
    by_cases h : 𝒟.D j (x i) = 0
    · exact ⟨0, h ▸ Γ.zero_mem⟩
    · have h1 : (field_transform_2 (𝒟.D j (x i)), _) ∈ Γ := (hw (false, .inr (.inr (.inr (.inr (.inl (i, j))))))).2
      rw [field_transform_2, if_neg h] at h1
      exact ⟨_, h1⟩
  choose g hg using eg
  generalize w canonical_frame_family = ζ' at hζ' dependent_pair_germ_bound ⊢
  generalize hx' : (fun i => w (coordinate_frame i)) = x'
  simp only [congrFun hx'] at base_bound_of_witness reindex_sigma_of_admissible h_loc_2788
  obtain ⟨t1, t2⟩ := hT K L Γ ζ ζ' x x' (fun i j => 𝒟.D j (x i)) g dependent_pair_germ_bound fun i => ⟨base_bound_of_witness i, (reindex_sigma_of_admissible i).2.2, hg i⟩
  obtain ⟨g1, g2⟩ := hG K 𝒟.D ζ x hζ
  have bs : ∀ c : TensorDensityOperator d, c.prime_factors_at_chart ζ' x' g ≠ 0 →
      c.exists_valuation_adapted_coordinates ζ x ≠ 0 ∧ c.exists_valuation_adapted_coordinates ζ' x' ≠ 0 ∧ ((c.exists_valuation_adapted_coordinates ζ x)⁻¹, (c.exists_valuation_adapted_coordinates ζ' x')⁻¹) ∈ Γ := fun c hc => by
    have h0 : c.exists_valuation_adapted_coordinates ζ x ≠ 0 := fun h => hc (funext fun j => hΓ _ (by
      have := (t1 c).2.2 j
      rwa [← g1, h, map_zero] at this))
    exact ⟨h0, (inv (.inr (.inr (.inl c))) (if_neg h0) (t1 c).1).2⟩
  obtain ⟨A, hA⟩ := hM L g fun j => by
    obtain ⟨P, hP⟩ := hx j
    refine ⟨fun i => aeval x' (pderiv i P), funext fun l => ?_⟩
    have h1 := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.mul_mem (aeval_pair_mem base_bound_of_witness (pderiv i P)) (hg i l)
    have h2 := hC K _ (𝒟.D l) x P
    rw [hP, 𝒟.coord] at h2
    refine graph_right_unique hΓ (a := if l = j then 1 else 0) ?_ ?_
    · rw [h2, Finset.sum_apply]
      rwa [Prod.ext (Prod.fst_sum (s := Finset.univ)) (Prod.snd_sum (s := Finset.univ)) (y := (_, _))] at h1
    · rw [Pi.single_apply]
      split_ifs
      exacts [Γ.one_mem, Γ.zero_mem]
  refine ⟨g, A, ⟨hζ', fun i => ⟨(reindex_sigma_of_admissible i).2.1, fun h => (h_loc_2788 i).2.1 (by rw [h, sub_self])⟩, fun c hc => (bs c hc).2.1⟩,
    hA, fun H hH => ?_⟩
  have hb := fun a => bs (H a) fun h => hH (Matrix.det_eq_zero_of_row_eq_zero a fun j => by
    rw [Matrix.of_apply, h, smul_zero, Pi.zero_apply])
  have pj := t2 H fun a => (hb a).2.2
  have eventually_eq_of_equal_invariants : complement_jacobian ζ x (fun i j => 𝒟.D j (x i)) H ≠ 0 := fun h => hH (hΓ _ (h ▸ pj))
  have v0 : ∀ a, (H a).val ζ x ≠ 0 := fun a => pow_ne_zero _ (hb a).1
  have sum_mul_map_sub_sum : ∀ a, eval_tensor_density ζ x (H a) = (H a).val ζ x := fun a => if_neg (v0 a)
  have p0 : ∏ a, (H a).val ζ x ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => v0 a
  have h_diff_67 : 𝒟.det (fun a => eval_tensor_density ζ x (H a)) =
      (∏ a, (H a).val ζ x) * complement_jacobian ζ x (fun i j => 𝒟.D j (x i)) H := by
    simp only [sum_mul_map_sub_sum]
    exact g2 H fun a => (hb a).1
  obtain ⟨π, hπ⟩ := 𝒯.full H (h_diff_67 ▸ mul_ne_zero p0 eventually_eq_of_equal_invariants)
  refine ⟨⟨_, hπ⟩, π, fun a => (inv (.inr (.inl (H (π a)))) (sum_mul_map_sub_sum _) (t1 _).2.1).1, ?_⟩
  have h1 : ((∏ i, eval_tensor_density ζ x (H (π i))) / 𝒟.det fun i => eval_tensor_density ζ x (H (π i)), _) ∈ Γ :=
    (hw (frame_component ⟨_, hπ⟩ 2)).2
  have h2 : (𝒟.det fun i => eval_tensor_density ζ x (H (π i))) =
      ((Equiv.Perm.sign π : ℤ) : K) * 𝒟.det fun a => eval_tensor_density ζ x (H a) :=
    Matrix.det_permute π (Matrix.of fun a i => 𝒟.D i (eval_tensor_density ζ x (H a)))
  rw [h2, h_diff_67, Equiv.prod_comp π fun a => eval_tensor_density ζ x (H a)] at h1
  simp only [sum_mul_map_sub_sum] at h1
  refine graph_right_unique hΓ (a := 1) ?_ Γ.one_mem
  convert Γ.pow_mem (Γ.mul_mem h1 pj) 2 using 1
  refine Prod.ext ?_ rfl
  show 1 = (_ / _ * _ : K) ^ 2
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h] <;> push_cast <;> field_simp

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
