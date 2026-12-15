module
public import P.ExistsRightInverseMinorBound_M48473

@[expose] public section

open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace PrimeBoundParameters
variable (L : PrimeBoundParameters)

private def recursive_affine_residue (t : ℤ) (y : ∀ k : ℕ, ZMod (L.MonotoneOrbitBounds k)) : ℕ → ℤ
  | 0 => t
  | j + 1 => (((((y (L.n - (j + 1))).val : ℕ) : ℤ) + (L.q₀ : ℤ) * recursive_affine_residue t y j : ℤ) :
      ZMod (L.MonotoneOrbitBounds (L.n - (j + 1)))).val

private theorem backward_lift_apply (top : characteristic_locus → ℤ) (ω : characteristic_locus) (j : ℕ) :
    L.backward_lift top j ω = L.recursive_affine_residue (top ω) (fun k => L.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [backward_lift, recursive_affine_residue, ih, exists_uniform_adjoint_residual_bound]

private theorem orbit_eq_of_tail_eq (t : ℤ) {y y' : ∀ k : ℕ, ZMod (L.MonotoneOrbitBounds k)} {j : ℕ} (hj : j ≤ L.n)
    (h : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m) : L.recursive_affine_residue t y j = L.recursive_affine_residue t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [recursive_affine_residue, ih (by omega) h', h (L.n - (j + 1)) le_rfl (by omega)]

private theorem residue_digit_val_1 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.MonotoneOrbitBounds k)) {k : ℕ} (hk : k < L.n) :
    L.recursive_affine_residue t y (L.n - k) =
      (((((y k).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.recursive_affine_residue t y (L.n - (k + 1)) : ℤ) : ZMod (L.MonotoneOrbitBounds k)).val := by
  obtain ⟨j, hj⟩ : ∃ j, L.n - k = j + 1 := ⟨L.n - k - 1, by omega⟩
  have hk' : k = L.n - (j + 1) := by omega
  have hj' : L.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem residue_digit_bounds (t : ℤ) (y : ∀ k : ℕ, ZMod (L.MonotoneOrbitBounds k)) {k : ℕ} (hk : k < L.n) :
    0 ≤ L.recursive_affine_residue t y (L.n - k) ∧ L.recursive_affine_residue t y (L.n - k) < L.MonotoneOrbitBounds k := by
  rw [L.residue_digit_val_1 t y hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

private theorem orbit_residue_recurrence (t : ℤ) (y : ∀ k : ℕ, ZMod (L.MonotoneOrbitBounds k)) {k : ℕ} (hk : k < L.n) :
    ((L.recursive_affine_residue t y (L.n - k) : ℤ) : ZMod (L.MonotoneOrbitBounds k)) =
      y k + (L.q₀ : ZMod (L.MonotoneOrbitBounds k)) * ((L.recursive_affine_residue t y (L.n - (k + 1)) : ℤ) : ZMod (L.MonotoneOrbitBounds k)) := by
  rw [L.residue_digit_val_1 t y hk]
  push_cast
  simp [ZMod.natCast_zmod_val]

private abbrev finset_condition_5 : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

private def exists_ratio_generators (ω : characteristic_locus) : L.finset_condition_5 := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.admissible_parameter_pair j ω, L.hypersurface_coefficient_family j ω))

private def extend_residue_tuple_1 (x : (k : Fin L.n) → ZMod (L.MonotoneOrbitBounds k)) : ∀ k : ℕ, ZMod (L.MonotoneOrbitBounds k) :=
  fun k => if h : k < L.n then x ⟨k, h⟩ else 0

private def exists_scaled_comparison_maps (t : L.finset_condition_5) : L.finset_condition_5 :=
  ((fun k : Fin L.n => ((L.recursive_affine_residue 0 (L.extend_residue_tuple_1 t.1) (L.n - k) : ℤ) : ZMod (L.MonotoneOrbitBounds k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem injective_scaled_comparison : Function.Injective L.exists_scaled_comparison_maps := by
  rintro ⟨x, z, r, c⟩ ⟨x', z', r', c'⟩ h
  simp only [exists_scaled_comparison_maps, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin L.n, L.recursive_affine_residue 0 (L.extend_residue_tuple_1 x) (L.n - k) = L.recursive_affine_residue 0 (L.extend_residue_tuple_1 x') (L.n - k) := by
    intro k
    have e := congrFun hx k
    obtain ⟨h0, h1⟩ := L.residue_digit_bounds 0 (L.extend_residue_tuple_1 x) k.2
    obtain ⟨h_loc_23187, h_loc_21736⟩ := L.residue_digit_bounds 0 (L.extend_residue_tuple_1 x') k.2
    rw [ZMod.intCast_eq_intCast_iff'] at e
    rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h_loc_23187 h_loc_21736] at e
  have commutator_of_weight_vector : ∀ k : Fin L.n,
      L.recursive_affine_residue 0 (L.extend_residue_tuple_1 x) (L.n - (k + 1)) = L.recursive_affine_residue 0 (L.extend_residue_tuple_1 x') (L.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < L.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : L.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [L.orbit_residue_recurrence 0 (L.extend_residue_tuple_1 x) k.2, L.orbit_residue_recurrence 0 (L.extend_residue_tuple_1 x') k.2, commutator_of_weight_vector k] at e
  have e' := add_right_cancel e
  simpa [extend_residue_tuple_1, k.2] using e'

private theorem top_residue_val (top : characteristic_locus → ℤ) {i : ℕ} (hi : i < L.n) (ω : characteristic_locus) :
    L.small top i ω =
      (((((L.X i ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small top (i + 1) ω : ℤ) : ZMod (L.MonotoneOrbitBounds i)).val := by
  simp only [small, L.backward_lift_apply]
  exact L.residue_digit_val_1 (top ω) (fun k => L.X k ω) hi

private theorem small_coordinate_bounds (top : characteristic_locus → ℤ) {i : ℕ} (hi : i < L.n) (ω : characteristic_locus) :
    0 ≤ L.small top i ω ∧ L.small top i ω < L.MonotoneOrbitBounds i := by
  simp only [small, L.backward_lift_apply]
  exact L.residue_digit_bounds _ _ hi

private theorem small_at_top (top : characteristic_locus → ℤ) (ω : characteristic_locus) : L.small top L.n ω = top ω := by
  simp [small, backward_lift]

private theorem small_coordinate_expansion (ω : characteristic_locus) : ∀ d k, L.n - k = d → k ≤ L.n →
    (∀ i, k ≤ i → i < L.n →
      L.small (exists_uniform_adjoint_residual_bound L.R) i ω = exists_uniform_adjoint_residual_bound (L.X i) ω + (L.q₀ : ℤ) * L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω) →
    L.small (fun _ => 0) k ω + (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω = L.small (exists_uniform_adjoint_residual_bound L.R) k ω ∧
      0 ≤ L.small (fun _ => 0) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have analytic_bound_of_normalizer_reduction : k = L.n := by omega
    subst analytic_bound_of_normalizer_reduction
    simp [small_at_top]
  | succ d ih =>
    intro k hd hk hno
    have analytic_bound_of_normalizer_reduction : k < L.n := by omega
    obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) (by omega) (fun i hi1 norm_inv_two_mul_i_le_one => hno i (by omega) norm_inv_two_mul_i_le_one)
    have hw := hno k le_rfl analytic_bound_of_normalizer_reduction
    obtain ⟨-, h_loc_19320⟩ := L.small_coordinate_bounds (exists_uniform_adjoint_residual_bound L.R) analytic_bound_of_normalizer_reduction ω
    have hR : 0 ≤ exists_uniform_adjoint_residual_bound L.R ω := by unfold exists_uniform_adjoint_residual_bound; positivity
    have ten_101 : (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) * (L.q₀ : ℤ) ^ (L.n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have ha0 : 0 ≤ (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) h2)
    have h_mem_925 : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω +
        (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω = L.small (exists_uniform_adjoint_residual_bound L.R) k ω := by
      rw [hw, ten_101, ← h1]
      simp only [exists_uniform_adjoint_residual_bound]
      ring
    have hq : 0 ≤ (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω := mul_nonneg (by positivity) hR
    have halt : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω < L.MonotoneOrbitBounds k := by
      linarith
    have hs0 : L.small (fun _ => 0) k ω =
        (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω := by
      rw [L.top_residue_val _ analytic_bound_of_normalizer_reduction, ZMod.val_intCast, Int.emod_eq_of_lt ha0 halt]
    rw [hs0]
    exact ⟨h_mem_925, ha0⟩

private theorem locus_measure_mono {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem measure_finset_union_le_sum (s : Finset ℕ) (A : ℕ → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, thi_100 (A i) := by
  unfold thi_100
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem orbit_bound_succ_mul_le {i : ℕ} (hi : i + 1 < L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.MonotoneOrbitBounds (i + 1) : ℕ) : ℝ) * ((L.u : ℕ) : ℝ) ≤ ((L.MonotoneOrbitBounds i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [MonotoneOrbitBounds, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  obtain ⟨t, ht⟩ : ∃ t, L.n - i - 1 = t + 1 := ⟨L.n - i - 2, by omega⟩
  have ht' : L.n - (i + 1) - 1 = t := by omega
  rw [ht, ht']
  nlinarith [L.one_le_b]

private theorem top_mul_1 {i : ℕ} (hi : i + 1 = L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ * ((L.u : ℕ) : ℝ) ≤ ((L.MonotoneOrbitBounds i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [MonotoneOrbitBounds, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  have h0 : L.n - i - 1 = 0 := by omega
  rw [h0]
  nlinarith [L.residue_eq_2, L.one_le_b]

private theorem small_coordinate_residual_step {i : ℕ} (hi : i < L.n) (ω : characteristic_locus) :
    L.small (exists_uniform_adjoint_residual_bound L.R) i ω = exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (L.X i) (fun ω => (L.q₀ : ℤ) * L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω)) ω := by
  rw [L.top_residue_val _ hi]
  simp only [exists_uniform_adjoint_residual_bound, valuation_of_directional_difference]
  congr 2
  push_cast
  simp [ZMod.natCast_zmod_val]

private theorem residual_error_le_inv {i : ℕ} (hi : i < L.n) :
    thi_100 (fun ω => L.small (exists_uniform_adjoint_residual_bound L.R) i ω ≠ exists_uniform_adjoint_residual_bound (L.X i) ω + (L.q₀ : ℤ) * L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω) ≤
      1 / ((L.u : ℕ) : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin L.n)
      (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))).prodCongr
      (Equiv.refl (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))).trans (Equiv.prodAssoc _ _ _)
  have h_mem_1269 : siegel_uniformization_1 fun ω => e (L.exists_ratio_generators ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv L.eventually_norm_sub_fderiv_le_second_variable e
  obtain ⟨h_loc_15161, -, hind⟩ :=
    (uniform_pair_iff (E := fun ω => (e (L.exists_ratio_generators ω)).1) (E' := fun ω => (e (L.exists_ratio_generators ω)).2)).mp h_mem_1269
  set V : characteristic_locus → ℤ := fun ω => (L.q₀ : ℤ) * L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω with hV
  have hF : observable_relation V (fun ω => (e (L.exists_ratio_generators ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : L.R ω = L.R ω' := h2
    simp only [hV]
    congr 1
    simp only [small, L.backward_lift_apply]
    rw [show exists_uniform_adjoint_residual_bound L.R ω = exists_uniform_adjoint_residual_bound L.R ω' by simp only [exists_uniform_adjoint_residual_bound, hR]]
    apply L.orbit_eq_of_tail_eq _ (by omega)
    intro m hm1 par_101
    exact congrFun h1 ⟨⟨m, par_101⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have h_loc_20598 : siegel_uniformization_1 (L.X i) := h_loc_15161
  have h_loc_10636 : Indep (L.X i) V := hind.mono (fun _ _ h => h) hF
  have hpos : (0 : ℝ) < ((L.MonotoneOrbitBounds i : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hu : (0 : ℝ) < ((L.u : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have exi_115 : (fun ω => L.small (exists_uniform_adjoint_residual_bound L.R) i ω ≠ exists_uniform_adjoint_residual_bound (L.X i) ω + (L.q₀ : ℤ) * L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω) =
      fun ω => exists_uniform_adjoint_residual_bound (valuation_of_directional_difference (L.X i) V) ω ≠ exists_uniform_adjoint_residual_bound (L.X i) ω + V ω := by
    funext ω
    rw [L.small_coordinate_residual_step hi ω]
  rw [exi_115]
  rcases Nat.lt_or_ge (i + 1) L.n with hlt | has_independent_restrictions
  · have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.MonotoneOrbitBounds (i + 1) : ℕ) : ℝ) := by
      intro ω
      obtain ⟨h0, h1⟩ := L.small_coordinate_bounds (exists_uniform_adjoint_residual_bound L.R) hlt ω
      have h_loc_23187 : (0 : ℝ) ≤ (L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω : ℝ) := by exact_mod_cast h0
      have h_loc_21736 : (L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω : ℝ) ≤ ((L.MonotoneOrbitBounds (i + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      simp only [hV]
      push_cast at h_loc_21736 ⊢
      rw [abs_of_nonneg (mul_nonneg (by positivity) h_loc_23187)]
      exact mul_le_mul_of_nonneg_left h_loc_21736 (by positivity)
    refine (measure_lift_add_error_le h_loc_20598 h_loc_10636 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.orbit_bound_succ_mul_le hlt
  · have combine_arithmetic_bounds : i + 1 = L.n := by omega
    have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      intro ω
      simp only [hV]
      rw [combine_arithmetic_bounds, L.small_at_top]
      have h0 : (0 : ℝ) ≤ (exists_uniform_adjoint_residual_bound L.R ω : ℝ) := by unfold exists_uniform_adjoint_residual_bound; positivity
      have h1 : (exists_uniform_adjoint_residual_bound L.R ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
        unfold exists_uniform_adjoint_residual_bound
        have := ZMod.val_lt (L.R ω)
        exact_mod_cast this.le
      push_cast
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (measure_lift_add_error_le h_loc_20598 h_loc_10636 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.top_mul_1 combine_arithmetic_bounds

theorem reindex_admissible_parameter_pair : ∃ γ : residue_coordinate_space,
    (∀ k < L.n, prime_power_lift_condition_reindex γ (L.X k) = derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (fun _ => 0) k)) ∧ prime_power_lift_condition_reindex γ L.R = L.R ∧
      prime_power_lift_condition_reindex γ L.Z = L.Z ∧ (∀ j < L.N, prime_power_lift_condition_reindex γ (L.admissible_parameter_pair j) = L.admissible_parameter_pair j ∧ prime_power_lift_condition_reindex γ (L.hypersurface_coefficient_family j) = L.hypersurface_coefficient_family j) ∧
      ∀ k < L.n, thi_100 (fun ω => exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex γ (valuation_of_directional_difference (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω)) ω ≠
        L.small (exists_uniform_adjoint_residual_bound L.R) k ω) ≤ L.n / (L.u : ℝ) := by
  classical
  let e : L.finset_condition_5 ≃ L.finset_condition_5 := Equiv.ofBijective L.exists_scaled_comparison_maps L.injective_scaled_comparison.bijective_of_finite
  have hU : siegel_uniformization_1 fun ω => e (L.exists_ratio_generators ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv L.eventually_norm_sub_fderiv_le_second_variable e
  obtain ⟨γ, hγ⟩ := conj' L.eventually_norm_sub_fderiv_le_second_variable.1 hU.1 (FiniteMeasureModels.uniformizations_equivalent L.eventually_norm_sub_fderiv_le_second_variable hU)
  have hc : ∀ ω, L.exists_ratio_generators (γ.1.symm ω) = L.exists_scaled_comparison_maps (L.exists_ratio_generators ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < L.n, prime_power_lift_condition_reindex γ (L.X k) = derivation_residue_set (L.MonotoneOrbitBounds k) (L.small (fun _ => 0) k) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : L.finset_condition_5 => t.1 ⟨k, hk⟩) (hc ω)
    change L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.MonotoneOrbitBounds k))
    refine h1.trans ?_
    change ((L.recursive_affine_residue 0 (L.extend_residue_tuple_1 (fun k : Fin L.n => L.X k ω)) (L.n - k) : ℤ) : ZMod (L.MonotoneOrbitBounds k)) = _
    congr 1
    simp only [small, L.backward_lift_apply]
    exact L.orbit_eq_of_tail_eq 0 (by omega) (fun m _ par_101 => by simp [extend_residue_tuple_1, par_101])
  have hR : prime_power_lift_condition_reindex γ L.R = L.R := funext fun ω => congrArg (fun t : L.finset_condition_5 => t.2.2.1) (hc ω)
  have int_109 : prime_power_lift_condition_reindex γ L.Z = L.Z := funext fun ω => congrArg (fun t : L.finset_condition_5 => t.2.1) (hc ω)
  have hcop : ∀ j < L.N, prime_power_lift_condition_reindex γ (L.admissible_parameter_pair j) = L.admissible_parameter_pair j ∧ prime_power_lift_condition_reindex γ (L.hypersurface_coefficient_family j) = L.hypersurface_coefficient_family j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : L.finset_condition_5 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : L.finset_condition_5 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, int_109, hcop, ?_⟩
  intro k hk
  have hlo_168 : ∀ ω, (∀ i, k ≤ i → i < L.n →
      L.small (exists_uniform_adjoint_residual_bound L.R) i ω = exists_uniform_adjoint_residual_bound (L.X i) ω + (L.q₀ : ℤ) * L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω) →
      exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex γ (valuation_of_directional_difference (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω)) ω = L.small (exists_uniform_adjoint_residual_bound L.R) k ω := by
    intro ω hno
    obtain ⟨h1, -⟩ := L.small_coordinate_expansion ω (L.n - k) k rfl hk.le hno
    have h_loc_3096 : L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.MonotoneOrbitBounds k)) :=
      congrFun (hX k hk) ω
    have h_mem_2484 : L.R (γ.1.symm ω) = L.R ω := congrFun hR ω
    obtain ⟨h_loc_8465, h_loc_22413⟩ := L.small_coordinate_bounds (exists_uniform_adjoint_residual_bound L.R) hk ω
    change ((((L.X k (γ.1.symm ω) +
      (((L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R (γ.1.symm ω) : ℤ) : ZMod (L.MonotoneOrbitBounds k))).val : ℕ) : ℤ)) = _
    rw [h_loc_3096, show exists_uniform_adjoint_residual_bound L.R (γ.1.symm ω) = exists_uniform_adjoint_residual_bound L.R ω by simp only [exists_uniform_adjoint_residual_bound, h_mem_2484], ← Int.cast_add, h1,
      ZMod.val_intCast, Int.emod_eq_of_lt h_loc_8465 h_loc_22413]
  calc thi_100 (fun ω => exists_uniform_adjoint_residual_bound (prime_power_lift_condition_reindex γ (valuation_of_directional_difference (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * exists_uniform_adjoint_residual_bound L.R ω)) ω ≠
        L.small (exists_uniform_adjoint_residual_bound L.R) k ω)
      ≤ thi_100 (fun ω => ∃ i ∈ Finset.Ico k L.n,
          L.small (exists_uniform_adjoint_residual_bound L.R) i ω ≠ exists_uniform_adjoint_residual_bound (L.X i) ω + (L.q₀ : ℤ) * L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω) := by
        apply locus_measure_mono
        intro ω hω
        by_contra hno
        push_neg at hno
        exact hω (hlo_168 ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k L.n, thi_100 (fun ω =>
          L.small (exists_uniform_adjoint_residual_bound L.R) i ω ≠ exists_uniform_adjoint_residual_bound (L.X i) ω + (L.q₀ : ℤ) * L.small (exists_uniform_adjoint_residual_bound L.R) (i + 1) ω) :=
        measure_finset_union_le_sum _ _
    _ ≤ ∑ i ∈ Finset.Ico k L.n, 1 / ((L.u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => L.residual_error_le_inv (Finset.mem_Ico.mp hi).2
    _ ≤ L.n / (L.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

end PrimeBoundParameters
end com_125
