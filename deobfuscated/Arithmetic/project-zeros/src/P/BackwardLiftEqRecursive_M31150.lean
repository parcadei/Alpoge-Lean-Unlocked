module

public import P.FrameVanishingAndIndependence_M56023
public import P.UniformizationRowSum_M31066

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace IntegralBasisPrimeParameters
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

private def recursive_residue_lift (t : 𝓞 L) (y : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds (G.n - (j + 1)))
      (exists_uniform_adjoint_residual_bound b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * recursive_residue_lift t y j))

private theorem backward_lift_eq_recursive (top : characteristic_locus → 𝓞 L) (ω : characteristic_locus) (j : ℕ) :
    G.backward_lift top j ω = G.recursive_residue_lift (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [backward_lift, recursive_residue_lift, ih]

private theorem recursive_residue_lift_congr (t : 𝓞 L) {y y' : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : G.recursive_residue_lift t y j = G.recursive_residue_lift t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [recursive_residue_lift, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

private theorem recursive_residue_lift_step (t : 𝓞 L) (y : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) {k : ℕ} (hk : k < G.n) :
    G.recursive_residue_lift t y (G.n - k) =
      exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds k) (exists_uniform_adjoint_residual_bound b (y k) + G.π k * G.recursive_residue_lift t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem recursive_lift_mod_coordinates (t : 𝓞 L) (y : ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) {k : ℕ} (hk : k < G.n) :
    basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.recursive_residue_lift t y (G.n - k)) =
      y k + basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.π k * G.recursive_residue_lift t y (G.n - (k + 1))) := by
  rw [G.recursive_residue_lift_step t y hk, basis_coordinates_mod_lift_1, basis_coordinates_mod_add, basis_coordinates_mod_lift_1]

private abbrev arithmetic_measure_space : Type :=
  ((k : Fin G.n) → mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) × mem_of_coordinate_extension D G.B₀ ×
    mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
      (Fin G.N → mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × mem_of_coordinate_extension D G.B₀)

private def characteristic_index (ω : characteristic_locus) : G.arithmetic_measure_space :=
  ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.admissible_parameter_pair j ω, G.hypersurface_coefficient_family j ω))

private def orbit_bound_extension (x : (k : Fin G.n) → mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ∀ k : ℕ, mem_of_coordinate_extension D (G.MonotoneOrbitBounds k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

private def galois_index_transform (t : G.arithmetic_measure_space) : G.arithmetic_measure_space :=
  ((fun k : Fin G.n => basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.recursive_residue_lift 0 (G.orbit_bound_extension t.1) (G.n - k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem coordinate_index_injective_3 : Function.Injective G.galois_index_transform := by
  rintro ⟨x, z, r, w⟩ ⟨x', z', r', w'⟩ h
  simp only [galois_index_transform, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin G.n,
      G.recursive_residue_lift 0 (G.orbit_bound_extension x) (G.n - k) = G.recursive_residue_lift 0 (G.orbit_bound_extension x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [G.recursive_residue_lift_step 0 _ k.2, basis_coordinates_mod_lift_1] at e ⊢
    rw [e]
  have commutator_of_weight_vector : ∀ k : Fin G.n,
      G.recursive_residue_lift 0 (G.orbit_bound_extension x) (G.n - (k + 1)) = G.recursive_residue_lift 0 (G.orbit_bound_extension x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [G.recursive_lift_mod_coordinates 0 (G.orbit_bound_extension x) k.2, G.recursive_lift_mod_coordinates 0 (G.orbit_bound_extension x') k.2, commutator_of_weight_vector k] at e
  have e' := add_right_cancel e
  simpa [orbit_bound_extension, k.2] using e'

private theorem small_lift_step (T : characteristic_locus → 𝓞 L) {i : ℕ} (hi : i < G.n) (ω : characteristic_locus) :
    G.small T i ω = exists_uniform_adjoint_residual_bound b (basis_coordinates_mod b (G.MonotoneOrbitBounds i) (exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small T (i + 1) ω)) := by
  simp only [small, G.backward_lift_eq_recursive]
  exact G.recursive_residue_lift_step (T ω) (fun k => G.X k ω) hi

private theorem small_lift_last (T : characteristic_locus → 𝓞 L) (ω : characteristic_locus) : G.small T G.n ω = T ω := by
  show G.backward_lift T (G.n - G.n) ω = T ω
  rw [Nat.sub_self]
  rfl

private theorem coordinate_residual_apply (T : characteristic_locus → 𝓞 L) (ω : characteristic_locus) : ∀ d k, G.n - k = d → k ≤ G.n →
    (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small T i ω =
        exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small T (i + 1) ω) →
    G.small (fun _ => 0) k ω + G.scaled_coordinate_measure k * T ω = G.small T k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have analytic_bound_of_normalizer_reduction : k = G.n := by omega
    subst analytic_bound_of_normalizer_reduction
    rw [G.small_lift_last, G.small_lift_last]
    simp [scaled_coordinate_measure]
  | succ d ih =>
    intro k hd hk hno
    have analytic_bound_of_normalizer_reduction : k < G.n := by omega
    have h1 := ih (k + 1) (by omega) (by omega) (fun i hi1 norm_inv_two_mul_i_le_one => hno i (by omega) norm_inv_two_mul_i_le_one)
    obtain ⟨hw0, h_loc_11357⟩ := hno k le_rfl analytic_bound_of_normalizer_reduction
    have hPi : G.scaled_coordinate_measure k = G.π k * G.scaled_coordinate_measure (k + 1) := Finset.prod_eq_prod_Ico_succ_bot analytic_bound_of_normalizer_reduction _
    rw [hw0, h_loc_11357, ← h1, hPi]
    ring

private theorem frame_matrix_mul_apply_mono_2 {A B : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω) : thi_100 A ≤ thi_100 B := by
  unfold thi_100
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem event_measure_exists_le (s : Finset ℕ) (A : ℕ → characteristic_locus → Prop) :
    thi_100 (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, thi_100 (A i) := by
  unfold thi_100
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem event_measure_or_le (A B : characteristic_locus → Prop) : thi_100 (fun ω => A ω ∨ B ω) ≤ thi_100 A + thi_100 B := by
  unfold thi_100
  have e : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_union_le _ _

private theorem small_recurrence_failure_bound (T : characteristic_locus → 𝓞 L)
    (hT : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.admissible_parameter_pair j ω = G.admissible_parameter_pair j ω') → T ω = T ω')
    (hle_123 : ∀ ω, basis_coordinate_size b (T ω) < G.is_conjugate_at_level) {i : ℕ} (hi : i < G.n) :
    thi_100 (fun ω => G.small T i ω ≠ exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small T (i + 1) ω) ≤ 1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin G.n)
      (fun k : Fin G.n => mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀))).prodCongr
      (Equiv.refl (mem_of_coordinate_extension D G.B₀ × mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × mem_of_coordinate_extension D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have h_mem_1269 : siegel_uniformization_1 fun ω => e (G.characteristic_index ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv G.eventually_norm_sub_fderiv_le_second_variable e
  obtain ⟨h_loc_15161, -, hind⟩ :=
    (uniform_pair_iff (E := fun ω => (e (G.characteristic_index ω)).1) (E' := fun ω => (e (G.characteristic_index ω)).2)).mp h_mem_1269
  have hF : observable_relation (fun ω => G.π i * G.small T (i + 1) ω) (fun ω => (e (G.characteristic_index ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : G.R ω = G.R ω' := h2
    have h3 := congrArg (fun p => p.2.2.2) h
    have hC : ∀ j < G.N, G.admissible_parameter_pair j ω = G.admissible_parameter_pair j ω' := fun j hj => congrArg Prod.fst (congrFun h3 ⟨j, hj⟩)
    show G.π i * G.small T (i + 1) ω = G.π i * G.small T (i + 1) ω'
    congr 1
    simp only [small, G.backward_lift_eq_recursive]
    rw [hT ω ω' hR hC]
    apply G.recursive_residue_lift_congr _ (by omega)
    intro m hm1 par_101
    exact congrFun h1 ⟨⟨m, par_101⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have h_loc_20598 : siegel_uniformization_1 (G.X i) := h_loc_15161
  have h_loc_10636 : Indep (G.X i) (fun ω => G.π i * G.small T (i + 1) ω) := hind.mono (fun _ _ h => h) hF
  have exi_115 : (fun ω => G.small T i ω ≠ exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small T (i + 1) ω) =
      fun ω => exists_uniform_adjoint_residual_bound b (translate_coordinates b (G.X i ω) (G.π i * G.small T (i + 1) ω)) ≠
        exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small T (i + 1) ω := by
    funext ω
    rw [G.small_lift_step T hi ω, basis_coordinates_mod_add, basis_coordinates_mod_lift_1]
    try rfl
  rw [exi_115]
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.MonotoneOrbitBounds i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have h_ne_zero_817 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have h_le_5475 : 0 ≤ G.prime_weight_2 := by linarith [G.one_le_value]
  obtain ⟨K, hK0, hK, hKu⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ ω, (basis_coordinate_size b (G.small T (i + 1) ω) : ℝ) ≤ K) ∧
      c ^ 4 * G.prime_weight_2 * K * (G.u : ℝ) ≤ (G.MonotoneOrbitBounds i : ℝ) := by
    rcases Nat.lt_or_ge (i + 1) G.n with hlt | has_independent_restrictions
    · refine ⟨(G.MonotoneOrbitBounds (i + 1) : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [G.small_lift_step T hlt ω]
        exact_mod_cast (residual_coordinate_size_lt b _).le
      · have h_loc_15795 : (G.u : ℝ) * (G.u : ℝ) * (G.MonotoneOrbitBounds (i + 1) : ℝ) = (G.MonotoneOrbitBounds i : ℝ) := by
          obtain ⟨t, ht⟩ : ∃ t, G.n - i - 1 = t + 1 := ⟨G.n - i - 2, by omega⟩
          have ht' : G.n - (i + 1) - 1 = t := by omega
          simp only [MonotoneOrbitBounds, u]
          rw [ht, ht']
          push_cast
          ring
        have hle : c ^ 4 * G.prime_weight_2 ≤ (G.u : ℝ) := G.le_u
        calc c ^ 4 * G.prime_weight_2 * (G.MonotoneOrbitBounds (i + 1) : ℝ) * (G.u : ℝ)
            = (c ^ 4 * G.prime_weight_2) * ((G.u : ℝ) * (G.MonotoneOrbitBounds (i + 1) : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.u : ℝ) * (G.MonotoneOrbitBounds (i + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (G.MonotoneOrbitBounds i : ℝ) := by rw [← h_loc_15795]; ring
    · have combine_arithmetic_bounds : i + 1 = G.n := by omega
      refine ⟨(G.is_conjugate_at_level : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [combine_arithmetic_bounds, G.small_lift_last]
        exact_mod_cast (hle_123 ω).le
      · have h_loc_15795 : (G.MonotoneOrbitBounds i : ℝ) = (G.u : ℝ) * (G.B₀ : ℝ) := by
          have h0 : G.n - i - 1 = 0     := by omega
          simp only [MonotoneOrbitBounds, u]
          rw [h0]
          push_cast
          ring
        have hle : c ^ 4 * G.prime_weight_2 * (G.is_conjugate_at_level : ℝ) ≤ (G.B₀ : ℝ) := G.scaled_prime_power_le
        rw [h_loc_15795]
        calc c ^ 4 * G.prime_weight_2 * (G.is_conjugate_at_level : ℝ) * (G.u : ℝ) = (G.u : ℝ) * (c ^ 4 * G.prime_weight_2 * (G.is_conjugate_at_level : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * (G.B₀ : ℝ)    := mul_le_mul_of_nonneg_left hle hu.le
  have hB : ∀ ω, basis_coordinate_size b (G.π i * G.small T (i + 1) ω) ≤ ⌊c ^ 3 * G.prime_weight_2 * K⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (basis_coordinate_size b (G.π i * G.small T (i + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.π i : 𝓞 L) : L) * basis_coordinate_size b (G.small T (i + 1) ω) :=
          G.law.basis_coordinate_size_mul_le _ _
      _ ≤ c ^ 3 * G.prime_weight_2 * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (G.norm_embedding_le_mul_height_of_ne_zero i) hc3) (hK ω) (Nat.cast_nonneg _)
            (mul_nonneg hc3 h_le_5475)
  refine (modular_shift_error_bound b h_loc_20598 h_loc_10636 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.prime_weight_2 * K⌋₊ : ℝ) ≤ c ^ 3 * G.prime_weight_2 * K := Nat.floor_le (mul_nonneg (mul_nonneg hc3 h_le_5475) hK0)
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.prime_weight_2 * K⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.prime_weight_2 * K) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_ne_zero_817 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.prime_weight_2 * K * (G.u : ℝ) := by ring
    _ ≤ (G.MonotoneOrbitBounds i : ℝ) := hKu
    _ = 1 * (G.MonotoneOrbitBounds i : ℝ) := by ring
private theorem reindex_eq_basis_coordinates_mod (is_analytic_over : characteristic_locus → mem_of_coordinate_extension D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'))
    (h_loc_16840 : is_analytic_over = G.R ∨ ∃ j < G.N, is_analytic_over = G.admissible_parameter_pair j) : ∃ γ : residue_coordinate_space,
    (∀ k < G.n, prime_power_lift_condition_reindex γ (G.X k) = fun ω => basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.small (fun _ => 0) k ω)) ∧
      ∀ k < G.n, thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (prime_power_lift_condition_reindex γ (fun ω => translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (is_analytic_over ω))) ω) ≠
        G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let e : G.arithmetic_measure_space ≃ G.arithmetic_measure_space := Equiv.ofBijective G.galois_index_transform G.coordinate_index_injective_3.bijective_of_finite
  have hU : siegel_uniformization_1 fun ω => e (G.characteristic_index ω) := FiniteMeasureModels.siegel_uniformization_comp_equiv G.eventually_norm_sub_fderiv_le_second_variable e
  obtain ⟨γ, hγ⟩ := conj' G.eventually_norm_sub_fderiv_le_second_variable.1 hU.1 (FiniteMeasureModels.uniformizations_equivalent G.eventually_norm_sub_fderiv_le_second_variable hU)
  have hc : ∀ ω, G.characteristic_index (γ.1.symm ω) = G.galois_index_transform (G.characteristic_index ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < G.n, prime_power_lift_condition_reindex γ (G.X k) = fun ω => basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.small (fun _ => 0) k ω) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : G.arithmetic_measure_space => t.1 ⟨k, hk⟩) (hc ω)
    change G.X k (γ.1.symm ω) = basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.small (fun _ => 0) k ω)
    refine h1.trans ?_
    change basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.recursive_residue_lift 0 (G.orbit_bound_extension (fun k : Fin G.n => G.X k ω)) (G.n - k)) = _
    congr 1
    simp only [small, G.backward_lift_eq_recursive]
    exact G.recursive_residue_lift_congr 0 (by omega) (fun m _ par_101 => by simp [orbit_bound_extension, par_101])
  have hR : prime_power_lift_condition_reindex γ G.R = G.R := funext fun ω => congrArg (fun t : G.arithmetic_measure_space => t.2.2.1) (hc ω)
  have hcop : ∀ j < G.N, prime_power_lift_condition_reindex γ (G.admissible_parameter_pair j) = G.admissible_parameter_pair j ∧ prime_power_lift_condition_reindex γ (G.hypersurface_coefficient_family j) = G.hypersurface_coefficient_family j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : G.arithmetic_measure_space => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : G.arithmetic_measure_space => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  have h_loc_9787 : prime_power_lift_condition_reindex γ is_analytic_over = is_analytic_over := by
    rcases h_loc_16840 with rfl | ⟨j, hj, rfl⟩
    · exact hR
    · exact (hcop j hj).1
  refine ⟨γ, hX, ?_⟩
  intro k hk
  have hlo_168 : ∀ ω, (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) i ω =
        exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) (i + 1) ω) →
      exists_uniform_adjoint_residual_bound b (prime_power_lift_condition_reindex γ (fun ω => translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (is_analytic_over ω))) ω) =
        G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) k ω := by
    intro ω hno
    have h1 := G.coordinate_residual_apply (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) ω (G.n - k) k rfl hk.le hno
    have h_loc_3096 : G.X k (γ.1.symm ω) = basis_coordinates_mod b (G.MonotoneOrbitBounds k) (G.small (fun _ => 0) k ω) := congrFun (hX k hk) ω
    have h_mem_2484 : is_analytic_over (γ.1.symm ω) = is_analytic_over ω := congrFun h_loc_9787 ω
    change exists_uniform_adjoint_residual_bound b (translate_coordinates b (G.X k (γ.1.symm ω)) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (is_analytic_over (γ.1.symm ω)))) = _
    rw [h_loc_3096, h_mem_2484, translate_coordinates, ← basis_coordinates_mod_add, h1, G.small_lift_step _ hk ω, basis_coordinates_mod_lift_1]
  have hw0 : ∀ i < G.n, thi_100 (fun ω => G.small (fun _ => 0) i ω ≠
      exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω) ≤ 1 / (G.u : ℝ) := fun i hi =>
    G.small_recurrence_failure_bound (fun _ => 0) (fun _ _ _ _ => rfl)
      (fun ω => by
        show basis_coordinate_size b 0 < G.is_conjugate_at_level
        rw [show basis_coordinate_size b (0 : 𝓞 L) = 0 by simp [basis_coordinate_size]]
        exact Nat.pos_of_ne_zero (NeZero.ne _)) hi
  have h_loc_13740 : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.admissible_parameter_pair j ω = G.admissible_parameter_pair j ω') →
      exists_uniform_adjoint_residual_bound b (is_analytic_over ω) = exists_uniform_adjoint_residual_bound b (is_analytic_over ω') := by
    intro ω ω' h hC
    rcases h_loc_16840 with rfl | ⟨j, hj, rfl⟩
    · rw [h]
    · rw [hC j hj]
  have h_loc_11357 : ∀ i < G.n, thi_100 (fun ω => G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) i ω ≠
      exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) (i + 1) ω) ≤ 1 / (G.u : ℝ) :=
    fun i hi => G.small_recurrence_failure_bound (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω))
      h_loc_13740
      (fun ω => residual_coordinate_size_lt b (is_analytic_over ω)) hi
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  calc thi_100 (fun ω => exists_uniform_adjoint_residual_bound b (prime_power_lift_condition_reindex γ (fun ω => translate_coordinates b (G.X k ω) (G.scaled_coordinate_measure k * exists_uniform_adjoint_residual_bound b (is_analytic_over ω))) ω) ≠
        G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) k ω)
      ≤ thi_100 (fun ω => ∃ i ∈ Finset.Ico k G.n,
          (G.small (fun _ => 0) i ω ≠ exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) i ω ≠
            exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) (i + 1) ω)) := by
        apply frame_matrix_mul_apply_mono_2
        intro ω hω
        by_contra hno
        push Not at hno
        exact hω (hlo_168 ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k G.n, thi_100 (fun ω =>
          G.small (fun _ => 0) i ω ≠ exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) i ω ≠
            exists_uniform_adjoint_residual_bound b (G.X i ω) + G.π i * G.small (fun ω => exists_uniform_adjoint_residual_bound b (is_analytic_over ω)) (i + 1) ω) :=
        event_measure_exists_le _ _
    _ ≤ ∑ i ∈ Finset.Ico k G.n, 2 / (G.u : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_Ico.mp hi).2
        have h2 : 2 / (G.u : ℝ) = 1 / (G.u : ℝ) + 1 / (G.u : ℝ) := by ring
        rw [h2]
        exact (event_measure_or_le _ _).trans (add_le_add (hw0 i hi') (h_loc_11357 i hi'))
    _ ≤ 2 * G.n / (G.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ hu.le
        have : ((G.n - k : ℕ) : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith

end IntegralBasisPrimeParameters
end com_125.Field

open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.GaloisAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_common_residue_coordinates (w : FlatUltrafilterModel L) (G : IntegralBasisPrimeParameters (w.is_transcendence_basis_sum_elim 1) w.extension_set_of_finset) (is_analytic_over : characteristic_locus → mem_of_coordinate_extension w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)))
    (h_loc_16840 : is_analytic_over = G.R ∨ ∃ j < G.N, is_analytic_over = G.admissible_parameter_pair j) : ∃ γ₀ : residue_coordinate_space,
    (∀ k < G.n, prime_power_lift_condition_reindex γ₀ (G.X k) = fun o => basis_coordinates_mod (w.is_transcendence_basis_sum_elim 1) (G.MonotoneOrbitBounds k) (G.small (fun _ => 0) k o)) ∧
    ∀ k < G.n, thi_100 (fun o => w.conjugate_integer_family 1 (prime_power_lift_condition_reindex γ₀ (w.galois_translate 1 (G.X k) fun o => G.scaled_coordinate_measure k * w.conjugate_integer_family 1 is_analytic_over o)) o ≠
      G.small (w.conjugate_integer_family 1 is_analytic_over) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
  obtain ⟨γ, hX, hpr⟩ := G.reindex_eq_basis_coordinates_mod is_analytic_over h_loc_16840
  haveI : Nonempty w.D := (w.is_transcendence_basis_sum_elim 1).index_nonempty
  have hD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  refine ⟨γ, hX, fun k hk => (hpr k hk).trans ?_⟩
  apply div_le_div_of_nonneg_right _ hu.le
  have h2n : (0 : ℝ) ≤ 2 * (G.n : ℝ) := by positivity
  exact le_mul_of_one_le_right h2n hD

end ExtendedRiemannHypothesis_1.GaloisAction.GaloisMeasures
