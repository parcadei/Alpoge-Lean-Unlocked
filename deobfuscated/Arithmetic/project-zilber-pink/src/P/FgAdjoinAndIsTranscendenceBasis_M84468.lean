import P.Closed_M31213

set_option autoImplicit false
namespace is_admissible_matrix
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (is_subalgebra_orbit_image : Set A → Prop)

def intermediate_polynomial_condition_3 : Prop := ∀ V, matrix_domain_condition X 𝓕 V → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧ (∀ Q ∈ 𝒬, is_subalgebra_orbit_image Q ∧ Q ⊆ V) ∧
  ∀ S, is_subalgebra_orbit_image S → S ⊆ V → ∃ Q ∈ 𝒬, S ⊆ Q
def exists_polynomial_nonzero_on_subset : Prop := ∀ V S, matrix_domain_condition X 𝓕 V → IsLeast {S | is_subalgebra_orbit_image S ∧ V ⊆ S} S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
  (∀ Q ∈ 𝒬, matrix_domain_condition X 𝓕 Q ∧ Q ⊂ V) ∧ ∀ T, is_subalgebra_orbit_image T → dim X 𝓕 T + dim X 𝓕 V < dim X 𝓕 S → V ∩ T ⊆ ⋃₀ 𝒬

variable {X 𝓕 is_subalgebra_orbit_image} {R : A → A → Prop} {N : ℕ}
theorem Closed_1.fg_adjoin_and_is_transcendence_basis {W : Set A} (h : Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem upper_bound_interpolation_restrict (hb : IsGreatest (exists_convex_interpolation_data X 𝓕 X) N) (W : Set A) : N ∈ upperBounds (exists_convex_interpolation_data X 𝓕 W) :=
  fun _ ⟨c, a, b⟩ => hb.2 ⟨c, a, fun i => ⟨(b i).1, (b i).1.1.fg_adjoin_and_is_transcendence_basis⟩⟩
theorem dimension_mono (hb : IsGreatest (exists_convex_interpolation_data X 𝓕 X) N) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le' fun _ ⟨c, a, b⟩ => le_csSup ⟨N, upper_bound_interpolation_restrict hb W'⟩ ⟨c, a, fun i => ⟨(b i).1, (b i).2.trans h⟩⟩
theorem invariant_closed_set_comparison (hb : IsGreatest (exists_convex_interpolation_data X 𝓕 X) N) {W W' : Set A} (hW : matrix_domain_condition X 𝓕 W) (hW' : matrix_domain_condition X 𝓕 W')
    (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' := by
  obtain ⟨c, a, b⟩ : dim X 𝓕 W ∈ exists_convex_interpolation_data X 𝓕 W := Nat.sSup_mem
    ⟨0, fun _ => W, fun i j e => absurd e (by omega), fun _ => ⟨hW, subset_rfl⟩⟩ ⟨N, upper_bound_interpolation_restrict hb W⟩
  refine le_csSup ⟨N, upper_bound_interpolation_restrict hb W'⟩ ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using (b _).2.trans_ssubset h
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact a i.castSucc_lt_succ
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hW'
    · simpa using ⟨(b i).1, (b i).2.trans h.subset⟩
theorem filtration_pairing_add_eq_integral (hb : IsGreatest (exists_convex_interpolation_data X 𝓕 X) N) {W S : Set A} (h : IsLeast {S | is_subalgebra_orbit_image S ∧ W ⊆ S} S) :
    local_derivation_defect X 𝓕 is_subalgebra_orbit_image W = dim X 𝓕 S - dim X 𝓕 W := by
  have : IsLeast {n | ∃ S, is_subalgebra_orbit_image S ∧ W ⊆ S ∧ dim X 𝓕 S = n} (dim X 𝓕 S) :=
    ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun n ⟨T, a, b, c⟩ => c ▸ dimension_mono hb (h.2 ⟨a, b⟩)⟩
  rw [local_derivation_defect, this.csInf_eq]
theorem local_defect_lower_bound (hb : IsGreatest (exists_convex_interpolation_data X 𝓕 X) N) {V P : Set A} (hP : matrix_domain_condition X 𝓕 P) (h : P ⊆ V) :
    ∃ W, domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W ∧ P ⊆ W ∧ local_derivation_defect X 𝓕 is_subalgebra_orbit_image W ≤ local_derivation_defect X 𝓕 is_subalgebra_orbit_image P := by
  have norm_sq_mul_pow_le_sum_of_squares : BddAbove (dim X 𝓕 '' {W | matrix_domain_condition X 𝓕 W ∧ W ⊆ V ∧ P ⊆ W ∧ local_derivation_defect X 𝓕 is_subalgebra_orbit_image W ≤ local_derivation_defect X 𝓕 is_subalgebra_orbit_image P}) :=
    ⟨N, by rintro _ ⟨W, -, rfl⟩; exact csSup_le' (upper_bound_interpolation_restrict hb W)⟩
  obtain ⟨W, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨P, by exact ⟨hP, h, subset_rfl, le_rfl⟩⟩) norm_sq_mul_pow_le_sum_of_squares
  refine ⟨W, ⟨a, b, fun W' x y z => not_le.1 fun hn => ?_⟩, c, d⟩
  exact absurd (le_csSup norm_sq_mul_pow_le_sum_of_squares ⟨W', ⟨x, z, c.trans y.subset, hn.trans d⟩, rfl⟩) (e ▸ not_le.2 (invariant_closed_set_comparison hb a x y))

theorem SmallParameterValuation.intermediate_polynomial_of_search_and_growth (h : SmallParameterValuation X 𝓕 is_subalgebra_orbit_image R N) : intermediate_polynomial_condition_3 X 𝓕 is_subalgebra_orbit_image := by
  obtain ⟨⟨-, -, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V hV => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W ∧ is_subalgebra_orbit_image W} ⊆ _),
    fun Q a => ⟨a.2, a.1.2.1⟩, fun S a b => ?_⟩
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := local_defect_lower_bound (is_subalgebra_orbit_image := is_subalgebra_orbit_image) hb (h1 S a) b
  obtain ⟨T, hT⟩ := h2 W tez_100.1
  rw [filtration_pairing_add_eq_integral hb hT, filtration_pairing_add_eq_integral hb (S := S) ⟨⟨a, subset_rfl⟩, fun _ x => x.2⟩] at analytic_tensor_entry
  refine ⟨W, ⟨tez_100, ?_⟩, twm_100⟩
  by_cases e : W = T
  · exact e ▸ hT.1.1
  · have := invariant_closed_set_comparison hb tez_100.1 (h1 T hT.1.1) (hT.1.2.ssubset_of_ne e)
    omega
theorem SmallParameterValuation.separating_levels_of_arithmetic_bounds (h : SmallParameterValuation X 𝓕 is_subalgebra_orbit_image R N) (hR : ∀ p ∈ X, R p p) : exists_polynomial_nonzero_on_subset X 𝓕 is_subalgebra_orbit_image := by
  obtain ⟨⟨h0, hc, h1, hb, h2⟩, h3, -⟩ := h
  refine fun V S hV hS => ⟨_, (h3 V hV).subset (fun _ a => a.1 : {W | domain_pair_condition X 𝓕 is_subalgebra_orbit_image V W ∧ W ≠ V} ⊆ _),
    fun Q a => ⟨a.1.1, a.1.2.1.ssubset_of_ne a.2⟩, fun T a b p hp => ?_⟩
  have sub : ∀ W, Closed_1 X 𝓕 W → p ∈ W → exists_bounded_galois_extension R {p} ⊆ W := fun W x y q ⟨p', map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ => hc W x ▸ ⟨p', map_zeta_ratio_inv_action ▸ y, determinant_product_equations_of_fintype⟩
  have hP := h0 p (hV.1.fg_adjoin_and_is_transcendence_basis hp.1)
  obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := local_defect_lower_bound (is_subalgebra_orbit_image := is_subalgebra_orbit_image) hb hP (sub V hV.1 hp.1)
  obtain ⟨T', hT⟩ := h2 _ hP
  have := dimension_mono hb (hT.2 ⟨a, sub T (h1 T a).1 hp.2⟩)
  refine ⟨W, ⟨tez_100, fun e => ?_⟩, twm_100 ⟨p, rfl, hR p (hV.1.fg_adjoin_and_is_transcendence_basis hp.1)⟩⟩
  rw [e, filtration_pairing_add_eq_integral hb hS, filtration_pairing_add_eq_integral hb hT] at analytic_tensor_entry
  omega
end is_admissible_matrix
