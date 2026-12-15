module
public import P.DistLeOfRareResidueError_M61427
public import P.PeriodLatticeMapConjugation_M69482
public import P.ExistsRingEquivOverCountable_M91246
public import P.MemBaseRangeOfGaloisFixed_M03178
public import P.SharpSzpiroConjectureHolds_M47446
public import P.FiniteOrbitAlgebraicity_M77491

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace PrimeValuations.C

theorem exists_common_number_field {K : Type} [Field K] (ι : K →+* ℂ) :
    ∃ f : AlgebraicClosure K →+* ℂ, f.comp (algebraMap K _) = ι := by
  let := ι.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    RingHom.ext (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes⟩

theorem ext : Ext := fun K _ _ ι => ⟨exists_ring_equiv_over_countable ι, fun z h => by
  obtain ⟨f, rfl⟩ := exists_common_number_field ι
  obtain ⟨y, rfl⟩ := dedekind_weierstrass_condition_14.bombieri_lang_height_hypothesis.finite_orbit_algebraicity f z {z} (Set.finite_singleton z)
    fun σ s => h σ fun x => s _
  obtain ⟨x, rfl⟩ := mem_base_range_of_galois_fixed (x := y) fun g => by
    obtain ⟨σ, s⟩ := dedekind_weierstrass_condition_14.bombieri_lang_height_hypothesis.extend_automorphism_to_complex f g
    exact f.injective ((s y).symm.trans (h σ fun x => by simp [s]))
  exact ⟨x, rfl⟩⟩

theorem weierstrass_p_eq_of_sub_mem_lattice {L : PeriodPair} {z w : ℂ} (h : z - w ∈ L.lattice) : L.weierstrassP z = L.weierstrassP w := by
  simpa using L.weierstrassP_add_coe w ⟨_, h⟩

theorem uniformization_lattice_membership_iff (σ : ℂ →+* ℂ) {W : WeierstrassCurve ℂ} {L M : PeriodPair} (hL : is_period_pair W L)
    (hM : is_period_pair (W.map σ) M) {t u : ℂ}
    (h : weierstrass_uniformization_point (W.map σ) M u = map_affine_weierstrass_point σ (weierstrass_uniformization_point W L t)) :
    (t ∈ L.lattice ↔ u ∈ M.lattice) ∧ (t ∉ L.lattice → M.weierstrassP u = σ (L.weierstrassP t)) := by
  have hF := sharp_szpiro_conjecture_holds_1
  have k : t ∈ L.lattice ↔ u ∈ M.lattice := by
    rw [← eq_zero_iff_mem_lattice hF hL, ← eq_zero_iff_mem_lattice hF hM, h]
    exact (map_eq_zero_iff (map_affine_points_1 σ rfl) (map_affine_points_injective σ rfl)).symm
  refine ⟨k, fun ht => ?_⟩
  obtain ⟨h₁, e₁⟩ := uniformization_point_eq_some hF hL ht
  obtain ⟨h₂, e₂⟩ := uniformization_point_eq_some hF hM (k.not.1 ht)
  rw [e₁, e₂] at h
  simp only [map_affine_weierstrass_point] at h
  injection h with hx
  simp only [weierstrass_uniformization_coordinate, map_sub, map_div₀, WeierstrassCurve.map_b₂, map_ofNat] at hx
  linear_combination hx

theorem exists_kernel_vector_or_bounded_multiplier (σ : ℂ →+* ℂ) {L₁ L₂ M₁ M₂ : PeriodPair} (a₂ : M₁.g₂ = σ L₁.g₂) (a₃ : M₁.g₃ = σ L₁.g₃)
    (b₂ : M₂.g₂ = σ L₂.g₂) (b₃ : M₂.g₃ = σ L₂.g₃) {β : ℂ} (h_ne_zero_720 : β ≠ 0)
    (hβ : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice) : (∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice) ∧
    ∀ z ∉ L₁.lattice, ∀ u ∉ M₁.lattice, M₁.weierstrassP u = σ (L₁.weierstrassP z) →
      (β * z ∈ L₂.lattice ↔ σ β * u ∈ M₂.lattice) ∧
      (β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * u) = σ (L₂.weierstrassP (β * z))) := by
  have hF := sharp_szpiro_conjecture_holds_1
  let W : WeierstrassCurve ℂ := ⟨0, 0, 0, -L₁.g₂ / 4, -L₁.g₃ / 4⟩
  have hL : is_period_pair W L₁ := by
    constructor <;> simp [W, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆] <;> ring
  have hM : is_period_pair (W.map σ) M₁ :=
    ⟨by rw [a₂, hL.1, W.map_c₄, map_div₀, map_ofNat], by rw [a₃, hL.2, W.map_c₆, map_div₀, map_ofNat]⟩
  obtain ⟨L', hL', c₂, c₃, -⟩ := exists_scaled_period_pair L₂ h_ne_zero_720
  obtain ⟨s, hs⟩ := exists_period_representatives (L := L₁) (L' := L') fun ω hω => (hL' ω).2 (hβ ω hω)
  obtain ⟨M', s', hs', e, he⟩ := exists_period_representatives_1 hF σ hL hM hs
  have h_loc_2974 := (map_ne_zero σ).2 h_ne_zero_720
  obtain ⟨M₃, h_loc_4806, d₂, d₃, -⟩ := exists_scaled_period_pair M₂ h_loc_2974
  have hM' : ∀ z, z ∈ M'.lattice ↔ σ β * z ∈ M₂.lattice := fun z => by
    rw [← h_loc_4806, lattice_eq_of_invariants_eq (L := M') (L' := M₃)]
    · rw [d₂, b₂, ← map_pow, ← map_mul, ← c₂, g_two_overlattice hs', g_two_overlattice hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂]
    · rw [d₃, b₃, ← map_pow, ← map_mul, ← c₃, g_three_overlattice hs', g_three_overlattice hs,
        ← Finset.sum_coe_sort s', ← Finset.sum_coe_sort s, ← e.sum_comp]
      simp only [fun t => (he t).1, map_add, map_sum, map_sub, map_mul, map_pow, map_ofNat, a₂, a₃]
  have m : ∀ ω ∈ M₁.lattice, σ β * ω ∈ M₂.lattice := fun ω h => (hM' ω).1 (hs'.1 h)
  refine ⟨m, fun z hz u hu h => ?_⟩
  obtain ⟨z', hz'⟩ := uniformization_surjective hF hM (map_affine_weierstrass_point σ (weierstrass_uniformization_point W L₁ z))
  have P0 := uniformization_lattice_membership_iff σ hL hM hz'
  have WittCoordinateLift := fun t : s => uniformization_lattice_membership_iff σ hL hM (t := z - t) (u := z' - e t) (by
    refine (map_sub (uniformization_hom hF hM) _ _).trans ?_
    refine Eq.trans ?_ (congrArg _ (map_sub (uniformization_hom hF hL) _ _)).symm
    refine Eq.trans ?_ (map_sub (map_affine_points_2 σ) _ _).symm
    exact congrArg₂ _ hz' (he t).2)
  have ker : β * z ∈ L₂.lattice ↔ σ β * z' ∈ M₂.lattice := by
    rw [← hL', ← hM']
    constructor
    · intro k
      obtain ⟨t, ht, k⟩ := (hs.2.2.2 z k).resolve_left hz
      simpa using add_mem (hs'.1 ((WittCoordinateLift ⟨t, ht⟩).1.1 k)) (hs'.2.1 _ (e ⟨t, ht⟩).2).1
    · intro k
      obtain ⟨t', ht, k⟩ := (hs'.2.2.2 z' k).resolve_left (P0.1.not.1 hz)
      obtain ⟨t, r⟩ := e.surjective ⟨t', ht⟩
      simpa using add_mem (hs.1 ((WittCoordinateLift t).1.2 (by rwa [r]))) (hs.2.1 _ t.2).1
  have val : β * z ∉ L₂.lattice → M₂.weierstrassP (σ β * z') = σ (L₂.weierstrassP (β * z)) := fun k => by
    have Q := fun t : s => (WittCoordinateLift t).2 fun h => k ((hL' z).1 (by simpa using add_mem (hs.1 h) (hs.2.1 _ t.2).1))
    rw [(weierstrass_p_scaled_lattice_sum h_loc_2974 hM' hs' z').1, (weierstrass_p_scaled_lattice_sum h_ne_zero_720 hL' hs z).1,
      ← Finset.sum_coe_sort s', ← e.sum_comp, ← Finset.sum_coe_sort s]
    simp only [map_mul, map_pow, map_inv₀, map_add, map_sum, map_sub, P0.2 hz, Q, fun t => (he t).1]
  rcases (hF M₁).2 u hu z' (P0.1.not.1 hz) (h.trans (P0.2 hz).symm) with k | k <;> have k := m _ k
  · rw [mul_sub] at k
    exact ⟨ker.trans ⟨fun a => by simpa using add_mem k a, fun a => by simpa using sub_mem a k⟩,
      fun a => (weierstrass_p_eq_of_sub_mem_lattice k).trans (val a)⟩
  · rw [mul_add] at k
    exact ⟨ker.trans ⟨fun a => by simpa using sub_mem k a, fun a => by simpa using sub_mem k a⟩,
      fun a => (weierstrass_p_eq_of_sub_mem_lattice (w := -(σ β * z')) (by simpa using k)).trans ((M₂.weierstrassP_neg _).trans (val a))⟩

def field_range_le_of_ratios_generate (τ : ℍ) (w : Fin 2 → ℤ) : ℂ := w 0 - w 1 * τ
def upper_half_plane_relation (β : ℂ) (X : matrix_degree_condition_1) (τ τ' : ℍ) : Prop := ∀ w, β * field_range_le_of_ratios_generate τ w = field_range_le_of_ratios_generate τ' (X *ᵥ w)

variable {τ τ' : ℍ} {X : matrix_degree_condition_1} {β : ℂ}

theorem valuation_base_change_of_order_one {z : ℂ} : z ∈ (period_pair_of_tau τ).lattice ↔ ∃ w, field_range_le_of_ratios_generate τ w = z :=
  PeriodPair.mem_lattice.trans ⟨fun ⟨m, n, e⟩ => ⟨![m, -n], by simpa [field_range_le_of_ratios_generate, period_pair_of_tau] using e⟩,
    fun ⟨w, e⟩ => ⟨w 0, -w 1, by simpa [field_range_le_of_ratios_generate, period_pair_of_tau, sub_eq_add_neg] using e⟩⟩

theorem lattice_coordinate_injective {w w' : Fin 2 → ℤ} (h : field_range_le_of_ratios_generate τ w = field_range_le_of_ratios_generate τ w') : w = w' := by
  have a : w 1 = w' 1 := by simpa [field_range_le_of_ratios_generate, τ.im_ne_zero] using congrArg Complex.im h
  have b : w 0 = w' 0 := by simpa [field_range_le_of_ratios_generate, a] using h
  exact funext (Fin.forall_fin_two.2 ⟨b, a⟩)

theorem upper_half_plane_relation.pow_mul_mem_of_span_mul_le (h : upper_half_plane_relation β X τ τ') : ∀ ω ∈ (period_pair_of_tau τ).lattice, β * ω ∈ (period_pair_of_tau τ').lattice := fun ω k => by
  obtain ⟨w, rfl⟩ := valuation_base_change_of_order_one.1 k
  exact valuation_base_change_of_order_one.2 ⟨_, (h w).symm⟩

theorem exists_nonzero_period_multiplier (h : PrescribedLocalFactors X τ τ') : ∃ β ≠ 0, upper_half_plane_relation β X τ τ' := by
  refine ⟨field_range_le_of_ratios_generate τ' ![X 0 0, X 1 0], fun z => ?_, fun w => ?_⟩
  · have := lattice_coordinate_injective (w' := 0) (z.trans (by simp [field_range_le_of_ratios_generate]))
    have a : X 0 0 = 0 := congrFun this 0
    have b : X 1 0 = 0 := congrFun this 1
    simpa [det_fin_two, a, b] using h.1
  · simp [field_range_le_of_ratios_generate, mulVec, dotProduct]
    linear_combination (-w 1 : ℂ) * h.2

theorem exists_matrix_of_lattice_inclusion (h_ne_zero_720 : β ≠ 0) (h : ∀ ω ∈ (period_pair_of_tau τ).lattice, β * ω ∈ (period_pair_of_tau τ').lattice) :
    ∃ X, PrescribedLocalFactors X τ τ' ∧ upper_half_plane_relation β X τ τ' := by
  obtain ⟨a, complex_linear_part_basis⟩ := valuation_base_change_of_order_one.1 (h _ (valuation_base_change_of_order_one.2 ⟨![1, 0], rfl⟩))
  obtain ⟨b, antilinear_part_eq⟩ := valuation_base_change_of_order_one.1 (h _ (valuation_base_change_of_order_one.2 ⟨![0, 1], rfl⟩))
  simp [field_range_le_of_ratios_generate] at complex_linear_part_basis antilinear_part_eq
  refine ⟨!![a 0, b 0; a 1, b 1], ⟨?_, ?_⟩, fun w => ?_⟩
  · have a1 := congrArg Complex.re complex_linear_part_basis
    have a2 := congrArg Complex.im complex_linear_part_basis
    have evr_100 := congrArg Complex.re antilinear_part_eq
    have blm_100 := congrArg Complex.im antilinear_part_eq
    simp at a1 a2 evr_100 blm_100
    have k : ((a 0 : ℝ) * b 1 - b 0 * a 1) * τ'.im = Complex.normSq β * τ.im := by
      rw [Complex.normSq_apply]
      linear_combination (b 1 * τ'.im) * a1 - β.re * blm_100 - (a 1 * τ'.im) * evr_100 + (β.re * τ.re - β.im * τ.im) * -a2
    have := (mul_pos_iff_of_pos_right τ'.im_pos).1 (k ▸ mul_pos (Complex.normSq_pos.2 h_ne_zero_720) τ.im_pos)
    simpa [det_fin_two] using (by exact_mod_cast this : (0 : ℤ) < a 0 * b 1 - b 0 * a 1)
  · simp
    linear_combination (τ : ℂ) * complex_linear_part_basis + antilinear_part_eq
  · simp [field_range_le_of_ratios_generate, mulVec, dotProduct]
    linear_combination (-w 0 : ℂ) * complex_linear_part_basis - w 1 * antilinear_part_eq

variable {N : ℕ} [NeZero N]

theorem local_integrality_bound {w : Fin 2 → ℤ} : field_range_le_of_ratios_generate τ w / N ∈ (period_pair_of_tau τ).lattice ↔ ∀ i, (w i : ZMod N) = 0 := by
  have : (N : ℂ) ≠ 0 := NeZero.ne _
  simp only [valuation_base_change_of_order_one, eq_div_iff this, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun ⟨v, e⟩ i => ⟨v i, ?_⟩, fun h => ?_⟩
  · rw [← lattice_coordinate_injective (τ := τ) (w := (N : ℤ) • v) (w' := w) (by rw [← e]; simp [field_range_le_of_ratios_generate]; ring)]; simp
  · choose v wed_100 using h
    exact ⟨v, by simp [field_range_le_of_ratios_generate, wed_100]; ring⟩

omit [NeZero N] in
theorem projection_eq_coordinate_pair (a : Fin 2 → ZMod N) : scaled_period_vector N a τ = field_range_le_of_ratios_generate τ (fun i => (a i).val) / N := by
  simp only [scaled_period_vector, field_range_le_of_ratios_generate, Int.cast_natCast]

theorem pair_mem_span_image {a : Fin 2 → ZMod N} : scaled_period_vector N a τ ∈ (period_pair_of_tau τ).lattice ↔ a = 0 := by
  simp [projection_eq_coordinate_pair, local_integrality_bound, funext_iff]

theorem upper_half_plane_relation.sum_vanishes_iff_on_uniqueness_sets (h : upper_half_plane_relation β X τ τ') (a : Fin 2 → ZMod N) :
    (β * scaled_period_vector N a τ ∈ (period_pair_of_tau τ').lattice ↔ dist_le_of_rare_residue_error N X *ᵥ a = 0) ∧
      (period_pair_of_tau τ').weierstrassP (β * scaled_period_vector N a τ) = modular_torsion_value N (dist_le_of_rare_residue_error N X *ᵥ a) τ' := by
  have k : β * scaled_period_vector N a τ - scaled_period_vector N (dist_le_of_rare_residue_error N X *ᵥ a) τ' ∈ (period_pair_of_tau τ').lattice := by
    have s : ∀ v w, field_range_le_of_ratios_generate τ' v - field_range_le_of_ratios_generate τ' w = field_range_le_of_ratios_generate τ' (v - w) := fun v w => by simp [field_range_le_of_ratios_generate]; ring
    rw [projection_eq_coordinate_pair, projection_eq_coordinate_pair, ← mul_div_assoc, h, ← sub_div, s, local_integrality_bound]
    simp [mulVec, dotProduct]
  exact ⟨Iff.trans ⟨fun a => by simpa using sub_mem a k, fun a => by simpa using add_mem k a⟩ pair_mem_span_image, weierstrass_p_eq_of_sub_mem_lattice k⟩

end PrimeValuations.C
