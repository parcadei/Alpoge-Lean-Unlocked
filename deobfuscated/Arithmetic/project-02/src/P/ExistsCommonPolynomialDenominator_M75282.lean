import P.ExistsFractionOfAdjoinEq_M34103
import P.ValueDirectSumGeLogCard_M09457

noncomputable section
namespace w_arith.UniformTestBounds.ValuationRestriction_5
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [Mie_100 K L]
  {W : ValuationSubring K} [H : BlockMatrixModel W] {f x y z : L} {U U' : ValuationSubring L} {b b' : PolynomialIdentityWitness L W} {V : ValuationExtensionWithFrame L W}
  {m : ℕ} {Q : Fin m → PadicComplexValuation K L} (ν : TranscendentalPlaceData W f Q)

theorem generated_pair_le_approximation_ring (hz : z ∈ preserves_product_and_polynomial_of_approx W.toSubring f) : gen W.toSubring {f, z} ≤ preserves_product_and_polynomial_of_approx W.toSubring f :=
  gen_mono_of_span_le.2 ⟨fun _ => algebra_map_mem_approximation, by rintro _ (rfl | rfl); exacts [mem_approximation_ring, hz]⟩

include ν in
theorem SmoothCoordinateFrame.exists_common_polynomial_denominator {a : W} (c : SmoothCoordinateFrame f z b a) : ∃ r ∈ gen W.toSubring {f, z}, b.ring.valuation r = 1 ∧
    ∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, r * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2⟩ := H.h.finite K L W H.rat f ν.tr
  set A := gen W.toSubring {f, z}
  have AB : A ≤ preserves_product_and_polynomial_of_approx W.toSubring f := generated_pair_le_approximation_ring c.mem
  have is_admissible_matrix : A ≤ b.ring.toSubring := fun x hx => log_height_le_of_local_bounds ν.tr (uniform_frame_bounds_of_polynomial_identity b) (approximation_le_column_bound ν.tr (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq (AB hx))
  have sp (x) : x ∈ Submodule.span A (s : Set L) ↔ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · induction h using Submodule.span_induction with
      | mem x h => exact h1 h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact mul_mem (AB a.2) h
    · have := h2 x h
      clear h
      induction this using Submodule.span_induction with
      | mem x h => exact Submodule.subset_span h
      | zero => exact zero_mem _
      | add _ _ _ _ h h' => exact add_mem h h'
      | smul a _ _ h => exact Submodule.smul_mem _ (⟨a, coordinate_condition_of_subfield_le le_rfl (by simp) a.2⟩ : A) h
  let I : Ideal A := (maximalIdeal b.ring).comap (Subring.inclusion is_admissible_matrix)
  have hI (y : A) : y ∈ I ↔ b.ring.valuation (y : L) < 1 := b.ring.valuation_lt_one_iff ⟨y, is_admissible_matrix y.2⟩
  have mul {y x : L} (hy : y ∈ A) (l : b.ring.valuation y < 1) (hx : x ∈ preserves_product_and_polynomial_of_approx W.toSubring f) :
      y * x ∈ I • Submodule.span A (s : Set L) := Submodule.smul_mem_smul ((hI ⟨y, hy⟩).2 l) ((sp x).2 hx)
  obtain ⟨r, shifted_commutator_sandwich_eq_zero, mul_106⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I) (N := 1)
    (N' := Submodule.span A (s : Set L)) ⟨s, rfl⟩ le_rfl fun x hx => by
      obtain ⟨c₀, μ, hμ, u, hu, v, wed_100, r, hr, rfl⟩ := c.split ν ((sp x).1 hx)
      exact Submodule.add_mem_sup (Submodule.mem_one.2 ⟨⟨_, algebra_map_mem_gen_1 c₀.2⟩, rfl⟩) (add_mem (add_mem
        (mul (sub_mem (coordinate_mem_generated_field (by simp)) (algebra_map_mem_gen_1 a.2)) c.lt hu) (mul (coordinate_mem_generated_field (by simp)) c.valuation_z_lt_one wed_100))
        (mul (algebra_map_mem_gen_1 μ.2) ((valuation_algebra_map_lt_one (uniform_frame_bounds_of_polynomial_identity b)).2 hμ) hr))
  refine ⟨r, r.2, by simpa using b.ring.valuation.map_eq_of_sub_lt (x := 1) (by simpa using (hI _).1 shifted_commutator_sandwich_eq_zero),
    fun x hx => ?_⟩
  obtain ⟨y, e⟩ := Submodule.mem_one.1 (mul_106 (Submodule.smul_mem_pointwise_smul x r _ ((sp x).2 hx)))
  exact (show (y : L) = r * x from e) ▸ y.2

theorem adjoin_pair_eq_top_of_cleared_generators (hf : Transcendental K f) {r : L} (tendsto_inv_pow_at_top_zero : r ≠ 0)
    (h : ∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, r * x ∈ gen W.toSubring {f, z}) : K⟮f, z⟯ = ⊤ := by
  obtain ⟨-, ⟨V, hV⟩, -, -, -, -, -, k, -⟩ := H.h.closure K L W H.rat f hf
  have le : gen W.toSubring {f, z} ≤ K⟮f, z⟯.toSubring :=
    gen_mono_of_span_le.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
  have (x) (hx : x ∈ V.V) : x ∈ K⟮f, z⟯ := by
    obtain ⟨s, h1, h2, h3⟩ := k V hV x hx
    have s0 : s ≠ 0 := fun e => by simp [e] at h2
    have : r * (s * x) / (r * s) ∈ K⟮f, z⟯ := div_mem (le (h _ h3)) (le (h _ h1))
    rwa [mul_div_mul_left _ _ tendsto_inv_pow_at_top_zero, mul_div_cancel_left₀ _ s0] at this
  exact eq_top_iff.2 fun x _ => (V.V.mem_or_inv_mem x).elim (this x) fun e => inv_mem_iff.1 (this _ e)

variable (f z) in
structure MonicPlaneModel (R : Subring K) (G : K[X][Y]) : Prop where
  mem : G ∈ analytic_family_algebra R
  monic : G.Monic
  degree : G.natDegree = finrank K⟮f⟯ L
  ker : ∀ p, aevalAeval f z p = 0 ↔ G ∣ p
  top : K⟮f, z⟯ = ⊤

theorem exists_monic_bivariate_relation (hf : Transcendental K f) (hz : z ∈ preserves_product_and_polynomial_of_approx W.toSubring f) (top : K⟮f, z⟯ = ⊤) :
    ∃ G, MonicPlaneModel f z W.toSubring G := by
  have := finite_dimensional_adjoin_transcendental hf
  let ψ : K[X] →+* K⟮f⟯ := (aeval (AdjoinSimple.gen K f)).toRingHom
  have hψ (p) : (ψ p : L) = aeval f p := (aeval_algHom_apply K⟮f⟯.val _ p).symm
  have inj : Function.Injective ψ := fun p q e => transcendental_iff_injective.1 hf (by rw [← hψ, ← hψ, e])
  have int : IsIntegral K⟮f⟯ z := .of_finite _ _
  have val (p : K[X][Y]) : aevalAeval f z p = aeval z (p.map ψ) := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, Polynomial.map_add, map_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial, ← hψ]
  have key (i) : ∃ p : K[X], (∀ j, p.coeff j ∈ W) ∧ ψ p = (minpoly K⟮f⟯ z).coeff i := by
    obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := hz
    have le : gen W.toSubring {f} ≤ K⟮f⟯.toSubring :=
      gen_mono_of_span_le.2 ⟨fun a _ => IntermediateField.algebraMap_mem _ a, subset_adjoin _ _⟩
    let ι : gen W.toSubring {f} →+* K⟮f⟯ := Subring.inclusion le
    have d := Polynomial.map_dvd (algebraMap K⟮f⟯ L) (minpoly.dvd K⟮f⟯ z (p := q.map ι) (by
      rw [aeval_def, eval₂_map]; exact definable_formula_exists_arrays))
    rw [Polynomial.map_map] at d
    obtain ⟨y, e⟩ := (lifts_iff_coeff_lifts _).1 (integralClosure.mem_lifts_of_monic_of_dvd_map L bracket_quadratic_form_le
      ((minpoly.monic int).map _) d) i
    rw [coeff_map] at e
    obtain ⟨p, p1, p2⟩ := (H.h.closure K L W H.rat f hf).2.2.2.2.2.1 (y : L) y.2
    rw [polynomial_valuation_condition_at_pair, show (y : L) = _ from e, Algebra.trace_algebraMap, ← hψ, Subtype.coe_inj, nsmul_eq_mul] at p1
    have n0 : (finrank K⟮f⟯ L : K⟮f⟯) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
    refine ⟨C (finrank K⟮f⟯ L : K)⁻¹ * p, fun j => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact mul_mem (by simpa using H.rat (finrank K⟮f⟯ L : ℚ)⁻¹) (p2 j)
    · rw [map_mul, ← p1]
      simp [ψ, n0]
  obtain ⟨G, e⟩ := (lifts_iff_coeff_lifts (f := ψ) _).2 fun i => (key i).imp fun _ h => h.2
  replace e : G.map ψ = minpoly K⟮f⟯ z := e
  have local_congruence_of_intertwining : G.Monic := inj.monic_map_iff.2 (e ▸ minpoly.monic int)
  refine ⟨G, mem_family_algebra_iff_coeff.2 fun i j => ?_, local_congruence_of_intertwining, ?_, fun p => ?_, top⟩
  · obtain ⟨p, p1, p2⟩ := key i
    rw [← e, coeff_map] at p2
    exact inj p2 ▸ p1 j
  · rw [← natDegree_map_eq_of_injective inj, e, ← Field.primitive_element_iff_minpoly_natDegree_eq,
      ← restrictScalars_eq_top_iff (K := K), adjoin_simple_adjoin_simple, top]
  · rw [val, ← map_dvd_map ψ inj local_congruence_of_intertwining, e, minpoly.dvd_iff]

variable (f z b) in
structure SmoothMonicPlaneFrame (a : W) (G h : K[X][Y]) : Prop extends SmoothCoordinateFrame f z b a where
  eqn : MonicPlaneModel f z W.toSubring G
  hmem : h ∈ analytic_family_algebra W.toSubring
  hunit : b.ring.valuation (aevalAeval f z h) = 1
  denom : ∀ x ∈ preserves_product_and_polynomial_of_approx W.toSubring f, aevalAeval f z h * x ∈ gen W.toSubring {f, z}

theorem exists_smooth_monic_plane_frame (hb : b.1 ∈ exists_bounded_irreducible_cover W f) (hr : f ∈ b.ring)
    (hN : ∀ b' ∈ ν.N, b'.exists_column_choice_for_det_product f = b.exists_column_choice_for_det_product f → ∃ a ∈ W, b'.2.valuation_pow_degree_le_of_total_degree_le (b'.1.dist_le_of_rare_residue_error (f - algebraMap K L a)) = 1) :
    ∃ z a G h, SmoothMonicPlaneFrame f z b a G h := by
  obtain ⟨z, a, c⟩ := exists_ltwo_coordinate ν hb hr hN
  obtain ⟨r, r1, r2, add_le_mul_add_div⟩ := c.exists_common_polynomial_denominator ν
  obtain ⟨G, hG⟩ := exists_monic_bivariate_relation ν.tr c.mem (adjoin_pair_eq_top_of_cleared_generators ν.tr (fun e => by simp [e] at r2) add_le_mul_add_div)
  obtain ⟨h, h1, rfl⟩ := exists_eval_encoding r1
  exact ⟨z, a, G, h, c, hG, h1, r2, add_le_mul_add_div⟩

variable {a : W} {G h : K[X][Y]} (c : SmoothMonicPlaneFrame f z b a G h)
include c

theorem SmoothMonicPlaneFrame.eval_ne_zero_iff_eventually : aevalAeval f z h ≠ 0 := fun e => by simpa [e] using c.hunit

theorem SmoothMonicPlaneFrame.polynomial_adjoin_le_gen : preserves_product_and_polynomial_of_approx W.toSubring f ≤ gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} := fun x hx => by
  have := mul_mem (coordinate_mem_generated_field (s := {f, z, (aevalAeval f z h)⁻¹}) (x := (aevalAeval f z h)⁻¹) (by simp))
    (coordinate_condition_of_subfield_le le_rfl (by simp [Set.insert_subset_iff]) (c.denom x hx))
  rwa [inv_mul_cancel_left₀ c.eval_ne_zero_iff_eventually] at this

theorem SmoothMonicPlaneFrame.aeval_aeval_mem_generated_ring (hf : Transcendental K f) {p : K[X][Y]} (hp : p ∈ analytic_family_algebra W.toSubring) :
    aevalAeval f z p ∈ b.exists_column_choice_for_det_product f := approximation_le_column_bound hf (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq (generated_pair_le_approximation_ring c.mem (aeval_aeval_mem_subring hp))

theorem SmoothMonicPlaneFrame.ring_le_of_generators_mem (hf : Transcendental K f) : gen W.toSubring {f, z, (aevalAeval f z h)⁻¹} ≤ b.exists_column_choice_for_det_product f := by
  have l := approximation_le_column_bound hf (uniform_frame_bounds_of_polynomial_identity b) c.exists_fraction_of_adjoin_eq
  refine gen_mono_of_span_le.2 ⟨fun _ e => l (algebra_map_mem_approximation e), ?_⟩
  rintro _ (rfl | rfl | rfl)
  exacts [l mem_approximation_ring, l c.mem, inv_mem_of_valuation_eq_one_1 hf (uniform_frame_bounds_of_polynomial_identity b) (c.aeval_aeval_mem_generated_ring hf c.hmem) c.hunit]

end w_arith.UniformTestBounds.ValuationRestriction_5
