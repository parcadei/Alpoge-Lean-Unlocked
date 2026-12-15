import P.IsAlgebraicOfSubset_M12003
import P.HomogeneousIdealVanishesSmul_M49144
import P.FgAdjoinAndIsTranscendenceBasis_M18852

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_polynomial_data_condition_1
open MvPolynomial Set
open SiegelGeometry.F hiding Closed_1 matrix_domain_condition dim local_derivation_defect domain_pair_condition exists_convex_interpolation_data
open SiegelGeometry (HomogeneousEliminationData)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data SeparatingFormFamily)
variable {A κ : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} {is_subalgebra_orbit_image h_arg_2979 : Set A → Prop} {V S : Set A}

abbrev InvolutionPreservingRepresentation (is_subalgebra_orbit_image : Set A → Prop) (V : Set A) : Set A → Prop := Maximal fun S => is_subalgebra_orbit_image S ∧ S ⊆ V
theorem closed_mono_family (h : 𝓕 ⊆ 𝓕') (c : SiegelGeometry.F.Closed_1 X 𝓕 V) : SiegelGeometry.F.Closed_1 X 𝓕' V := c.imp fun _ a => ⟨a.1.trans h, a.2⟩
theorem complex_point_set_mono (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : complex_point_set θ K ⊆ complex_point_set θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
section
variable (n1 : exists_symplectic_action_with_shift) (n : NoetherianHeightHypotheses X 𝓕)
include n1 n
theorem eq_limit_of_normalized_gap {W W'} (a : SiegelGeometry.F.matrix_domain_condition X 𝓕 W) (b : SiegelGeometry.F.matrix_domain_condition X 𝓕 W') (l : W ⊆ W') (d : SiegelGeometry.F.dim X 𝓕 W' ≤ SiegelGeometry.F.dim X 𝓕 W) : W = W' :=
  by_contra fun e => (((n1 _ _ _ n).2.2.2.2 W a).2 W' b (l.ssubset_of_ne e)).not_ge d
theorem orbit_image_satisfies_domain_pair_condition (s : zilber_pink_height_bound_2 X 𝓕 is_subalgebra_orbit_image) (h : InvolutionPreservingRepresentation is_subalgebra_orbit_image V S) : SiegelGeometry.F.domain_pair_condition X 𝓕 is_subalgebra_orbit_image V S := ⟨s.1 S h.1.1, h.1.2, fun W w l u => by
  have a : sInf {m | ∃ T, is_subalgebra_orbit_image T ∧ S ⊆ T ∧ SiegelGeometry.F.dim X 𝓕 T = m} ≤ SiegelGeometry.F.dim X 𝓕 S := Nat.sInf_le ⟨S, h.1.1, subset_rfl, rfl⟩
  obtain ⟨T₀, t₀, -⟩ := s.2 W w
  obtain ⟨T, t1, t2, matrix_submodule_bound_combined⟩ := Nat.sInf_mem (s := {m | ∃ T, is_subalgebra_orbit_image T ∧ W ⊆ T ∧ SiegelGeometry.F.dim X 𝓕 T = m}) ⟨_, T₀, t₀.1, t₀.2, rfl⟩
  have : SiegelGeometry.F.dim X 𝓕 W < SiegelGeometry.F.dim X 𝓕 T := not_le.1 fun d => l.2 (h.2 ⟨eq_limit_of_normalized_gap n1 n w (s.1 T t1) t2 d ▸ t1, u⟩ l.1)
  unfold SiegelGeometry.F.local_derivation_defect
  omega⟩
theorem exists_invariant_intermediate_orbit (s : ∀ S, is_subalgebra_orbit_image S → SiegelGeometry.F.matrix_domain_condition X 𝓕 S) (h : is_subalgebra_orbit_image S) (l : S ⊆ V) : ∃ Q, InvolutionPreservingRepresentation is_subalgebra_orbit_image V Q ∧ S ⊆ Q := by
  have norm_sq_mul_pow_le_sum_of_squares : BddAbove (SiegelGeometry.F.dim X 𝓕 '' {T | (is_subalgebra_orbit_image T ∧ T ⊆ V) ∧ S ⊆ T}) :=
    ⟨SiegelGeometry.F.dim X 𝓕 X, forall_mem_image.2 fun T t => (n1 _ _ _ n).2.2.2.1 _ _ (saturation_of_divisor_data.1 (s T t.1.1).1).1⟩
  obtain ⟨Q, ⟨a, b⟩, e⟩ := Nat.sSup_mem ⟨_, mem_image_of_mem _ (show S ∈ {T | (is_subalgebra_orbit_image T ∧ T ⊆ V) ∧ S ⊆ T} from ⟨⟨h, l⟩, subset_rfl⟩)⟩ norm_sq_mul_pow_le_sum_of_squares
  exact ⟨Q, ⟨a, fun T t u => (eq_limit_of_normalized_gap n1 n (s Q a.1) (s T t.1) u ((le_csSup norm_sq_mul_pow_le_sum_of_squares ⟨T, ⟨t, b.trans u⟩, rfl⟩).trans e.ge)).ge⟩, b⟩
theorem finite_of_orbit_cover (s : ∀ S, is_subalgebra_orbit_image S → SiegelGeometry.F.matrix_domain_condition X 𝓕 S) {𝒞 : Set (Set A)} (f : 𝒞.Finite) (c : ∀ Y ∈ 𝒞, SiegelGeometry.F.Closed_1 X 𝓕 Y ∧ Y ⊆ V)
    (h : ∀ Y ∈ 𝒞, {S | InvolutionPreservingRepresentation is_subalgebra_orbit_image Y S}.Finite) (u : ∀ S, is_subalgebra_orbit_image S → S ⊆ V → S ⊆ ⋃₀ 𝒞) : {S | InvolutionPreservingRepresentation is_subalgebra_orbit_image V S}.Finite :=
  (f.biUnion h).subset fun S a =>
    let ⟨Y, y, l⟩ := ((n1 _ _ _ n).2.2.1 𝒞 f fun Y y => (c Y y).1).2 S (s S a.1.1) (u S a.1.1 a.1.2)
    mem_biUnion y ⟨⟨a.1.1, l⟩, fun _ t => a.2 ⟨t.1, t.2.trans (c Y y).2⟩⟩
theorem finite_involution_preserving_representations (s : ∀ S, is_subalgebra_orbit_image S → SiegelGeometry.F.matrix_domain_condition X 𝓕 S) (v : SiegelGeometry.F.Closed_1 X 𝓕 V)
    (h : ∀ Y, SiegelGeometry.F.matrix_domain_condition X 𝓕 Y → Y ⊆ V → {S | InvolutionPreservingRepresentation is_subalgebra_orbit_image Y S}.Finite) : {S | InvolutionPreservingRepresentation is_subalgebra_orbit_image V S}.Finite :=
  finite_of_orbit_cover n1 n s ((n1 _ _ _ n).2.1 V v).1 (fun _ y => ⟨y.1.1.1, y.1.2⟩) (fun Y y => h Y y.1.1 y.1.2)
    fun _ _ l => l.trans ((n1 _ _ _ n).2.1 V v).2.le
variable {G : Type} [Group G] {a : G → A → A} {Λ : Subgroup G} (c : SeparatingFormFamily a Λ X 𝓕 𝓕') (s : ∀ S, is_subalgebra_orbit_image S → SiegelGeometry.F.matrix_domain_condition X 𝓕 S)
  (s2 : ∀ S', h_arg_2979 S' ↔ ∃ S, is_subalgebra_orbit_image S ∧ S' = exists_nsmul_mem_lattice_span a ⊤ S)
include c s s2
theorem finite_orbit_of_matrix_domain (n' : NoetherianHeightHypotheses X 𝓕') (s1 : ∀ S, is_subalgebra_orbit_image S → ∀ γ, is_subalgebra_orbit_image (a γ '' S))
    (h : ∀ V, SiegelGeometry.F.matrix_domain_condition X 𝓕' V → {S | InvolutionPreservingRepresentation h_arg_2979 V S}.Finite) (V₀) (v₀ : SiegelGeometry.F.matrix_domain_condition X 𝓕 V₀) : {S | InvolutionPreservingRepresentation is_subalgebra_orbit_image V₀ S}.Finite := by
  by_contra reduction_of_canonical_height_hypotheses
  obtain ⟨V, ⟨v, hV⟩, m⟩ := n.wf {V | SiegelGeometry.F.matrix_domain_condition X 𝓕 V ∧ ¬ {S | InvolutionPreservingRepresentation is_subalgebra_orbit_image V S}.Finite} ⟨V₀, v₀, reduction_of_canonical_height_hypotheses⟩ fun _ u => u.1.1
  choose! f f1 f2 using fun S' => (s2 S').1
  have i := (n1 _ _ _ n).1
  have is_semisimple_ad_of_commuting := fun {W} (w : SiegelGeometry.F.matrix_domain_condition X 𝓕 W) => differential_continuity_condition.ControlledDifferentialFactorization.subset_lattice_closure c.act (saturation_of_divisor_data.1 w.1).1
  refine hV (finite_of_orbit_cover n1 n s (((h _ (c.fg_adjoin_and_is_transcendence_basis v)).biUnion fun S' u => (c.definable_of_prime_presentations _ (s _ (f1 S' u.1.1)).1).1).image (V ∩ ·)) ?_ ?_ ?_)
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    exact ⟨i _ _ v.1 (s _ (s1 _ (f1 S' u.1.1) γ)).1, inter_subset_left⟩
  · rintro _ ⟨T, t, rfl⟩
    obtain ⟨S', u, γ, -, rfl⟩ := mem_iUnion₂.1 t
    have w := s1 _ (f1 S' u.1.1) γ
    refine finite_involution_preserving_representations n1 n s (i _ _ v.1 (s _ w).1) fun Y y l => by_contra fun z => hV ?_
    have l' := (m ⟨y, z⟩ (l.trans inter_subset_left)).trans (l.trans inter_subset_right)
    have := c.strict n.wf v.1 (s _ w) l' (fun _ ⟨x, x1, deformed_anticommutator⟩ => u.1.2 ((f2 S' u.1.1).ge ⟨γ, trivial, x, x1, deformed_anticommutator.symm⟩))
    exact (finite_singleton _).subset fun S b => (b.1.2.trans l').antisymm (b.2 ⟨w, this⟩ (b.1.2.trans l'))
  · intro S b l x u
    obtain ⟨Q, q, l'⟩ := exists_invariant_intermediate_orbit n1 n' (is_subalgebra_orbit_image := h_arg_2979) (fun S' t => (f2 S' t).symm ▸ c.fg_adjoin_and_is_transcendence_basis (s _ (f1 S' t))) ((s2 _).2 ⟨S, b, rfl⟩)
      (differential_continuity_condition.ControlledDifferentialFactorization.lattice_span_value_mono l)
    obtain ⟨γ, -, y, mixed_anticommutator_eq_scaled_delta, y2⟩ := (f2 Q q.1.1).le (l' (is_semisimple_ad_of_commuting (s S b) u))
    exact ⟨_, ⟨_, mem_biUnion q ⟨γ, trivial, rfl⟩, rfl⟩, l u, y, mixed_anticommutator_eq_scaled_delta, y2.symm⟩
theorem finite_orbit_of_closed_transfer (h : ∀ V, SiegelGeometry.F.matrix_domain_condition X 𝓕 V → {S | InvolutionPreservingRepresentation is_subalgebra_orbit_image V S}.Finite) (v : SiegelGeometry.F.Closed_1 X 𝓕' V) : {S | InvolutionPreservingRepresentation h_arg_2979 V S}.Finite :=
  ((finite_involution_preserving_representations n1 n s ((c.cl V).1 v).1 fun Y y _ => h Y y).image (exists_nsmul_mem_lattice_span a ⊤)).subset fun S' b => by
    obtain ⟨S, u, rfl⟩ := (s2 S').1 b.1.1
    obtain ⟨Q, q, l⟩ := exists_invariant_intermediate_orbit n1 n s u ((differential_continuity_condition.ControlledDifferentialFactorization.subset_lattice_closure c.act (saturation_of_divisor_data.1 (s S u).1).1).trans b.1.2)
    exact ⟨Q, q, (b.2 ⟨(s2 _).2 ⟨Q, q.1.1, rfl⟩, (differential_continuity_condition.ControlledDifferentialFactorization.lattice_span_value_mono q.1.2).trans ((c.cl V).1 v).2.le⟩ (differential_continuity_condition.ControlledDifferentialFactorization.lattice_span_value_mono l)).antisymm
      (differential_continuity_condition.ControlledDifferentialFactorization.lattice_span_value_mono l)⟩
end

theorem exists_uniform_lattice_bound_1 (C : ℝ) (c k : ℕ) : ∃ D : ℕ, ∀ d : ℕ, (d : ℝ) ≤ C * ((c * d ^ k + 1 : ℕ) : ℝ) ^ ((k + 1 + 1 : ℕ) : ℝ)⁻¹ → d ≤ D := by
  refine ⟨⌈C⌉₊ ^ (k + 1 + 1) * (c + 1), fun d h => ?_⟩
  obtain rfl | d0 := d.eq_zero_or_pos
  · exact Nat.zero_le _
  have := pow_le_pow_left₀ d.cast_nonneg (h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))) (k + 1 + 1)
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at this
  have t : d ^ (k + 1 + 1) ≤ ⌈C⌉₊ ^ (k + 1 + 1) * (c * d ^ k + 1) := by exact_mod_cast this
  have p := pow_pos d0 k
  refine le_of_mul_le_mul_right (((pow_succ' d k).ge.trans (Nat.pow_le_pow_right d0 (Nat.le_succ _))).trans (t.trans ?_)) p
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (by nlinarith)
variable {θ : A → κ → ℂ} {p q : A} {σ : ℂ ≃+* ℂ}
theorem polarization_symm {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x :=
  let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem div_eq_of_homogeneous_elimination_1 {x y z : κ → ℂ} (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem degree_condition_of_elimination {E d} {x y : κ → ℂ} (h : complex_polynomial_ideal_degree_condition E d x) (e : HomogeneousEliminationData x y) : complex_polynomial_ideal_degree_condition E d y := by
  obtain ⟨s, a, rfl⟩ := e
  exact h.imp fun L b => ⟨b.1, b.2.1, fun i j => (congrArg (· ∈ L) (mul_div_mul_left (x j) (x i) a)).mpr (b.2.2 i j)⟩
theorem homogeneous_coordinate_ratios {c₀} (h : θ p c₀ ≠ 0) : HomogeneousEliminationData (θ p) (exists_intermediate_field_with_indep_generators θ c₀ p) := ⟨_, inv_ne_zero h, funext fun _ => div_eq_inv_mul _ _⟩
theorem homogeneous_vanishing_iff_1 {x y : κ → ℂ} (e : HomogeneousEliminationData x y) {P : MvPolynomial κ ℂ} {k} (h : P.IsHomogeneous k) : eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, a, rfl⟩ := e
  rw [BoundedIntegralSolution.homogeneous_ideal_vanishes_smul h, mul_eq_zero, or_iff_right (pow_ne_zero _ a)]
theorem conj_symm_cancel (h : FilteredMatrixExpansion X θ σ p q) : FilteredMatrixExpansion X θ σ.symm q p := by
  obtain ⟨a, b, s, c, e⟩ := h
  exact ⟨b, a, polarization_symm ⟨σ.symm s, (map_ne_zero _).2 c, funext fun i => by simp [e]⟩⟩
theorem homogeneous_vanishing_iff_after_conjugation (h : FilteredMatrixExpansion X θ σ p q) {P : MvPolynomial κ ℂ} {k} (a : P.IsHomogeneous k) :
    eval (θ q) (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  rw [homogeneous_vanishing_iff_1 h.2.2 (a.map _), ← σ.map_eq_zero_iff (x := eval (θ p) P)]
  exact Eq.congr_left (map_eval σ.toRingHom (θ p) P).symm
theorem algebraic_locus_membership_transfer (h : FilteredMatrixExpansion X θ σ p q) {x y} (h' : FilteredMatrixExpansion X θ σ x y) (m : x ∈ exists_column_choice_for_det_product X θ Alg_100 p) : y ∈ exists_column_choice_for_det_product X θ Alg_100 q := ⟨h'.2.1, by
  rintro _ ⟨k, P, a, b, rfl⟩ z
  exact (homogeneous_vanishing_iff_after_conjugation (conj_symm_cancel h') a).1 (m.2 _ ⟨k, _, a.map _, fun μ => by
    rw [coeff_map]
    exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (b μ)).algHom σ.symm.toRingHom.toRatAlgHom), rfl⟩
    ((homogeneous_vanishing_iff_after_conjugation (conj_symm_cancel h) a).2 z))⟩
theorem exists_nearby_value_with_bounded_finset {E : Subfield ℂ} (h : SiegelGeometry.F.Closed_1 X (complex_point_set θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) {t : Fin w → ℂ}
    (ht : ∀ i, t i ∈ E) : SiegelGeometry.F.Closed_1 X (complex_point_set θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  refine saturation_of_divisor_data.2 ⟨fun _ a => (saturation_of_divisor_data.1 h).1 a.1, fun x a b => ?_⟩
  by_cases v : x ∈ V
  · obtain ⟨i, e⟩ := not_forall.1 fun e => b ⟨v, e⟩
    refine ⟨_, ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
      fun m => ?_, rfl⟩, by simpa [sub_eq_zero] using e, fun y u => by simp [u.2 i]⟩
    rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
    refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
    all_goals first | exact E.one_mem | exact E.zero_mem
  · exact ((saturation_of_divisor_data.1 h).2 x a v).imp fun f u => ⟨u.1, u.2.1, fun y z => u.2.2 y z.1⟩
end finite_scale_index.analytic_polynomial_data_condition_1
