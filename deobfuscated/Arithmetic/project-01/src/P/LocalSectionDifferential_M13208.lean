import P.ExistsValuationAdaptedCoordinates_M57733
import P.ContDiffClmApplyOfContDiff_M80173
import P.ExistsLocalAnalyticFactorization_M84988

namespace DualLieFrames.T

open CategoryTheory AlgebraicGeometry Matrix int_106 ComplexArithmetic.K is_dependent_over_set Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Equ_100} {e : Alg_100 →+* ℂ} {B : Abe_100 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ PairedCoreHypotheses.WittCoordinateLift B (e.comp (algebraMap M Alg_100))} {σ : RingAut ℂ}
section
open PairedCoreHypotheses is_dependent_over_set.DifferentialLieComparison
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : PairedCoreHypotheses.AbelianUniformizationCondition (σ := i) t u)
include hu

theorem frequently_preimage_top {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty) (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).derivation_compatibility_of_realizations ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).derivation_compatibility_of_realizations ⁻¹ᵁ O} := isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).derivation_compatibility_of_realizations ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, tez_100, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).derivation_compatibility_of_realizations default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.integral_of_derivation_valuation_bounds W 0).1 x (valuation_le_iff_inv_mul_mem_comap.2 tez_100)
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v wed_100 c => ?_
    obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le ⟨_, valuation_le_iff_inv_mul_mem_comap.1 c⟩ (valuation_le_iff_inv_mul_mem_comap.1 (hε wed_100))
    refine (eventually_ne_of_injective_fderiv (hε wed_100) s).1 (valuation_le_iff_inv_mul_mem_comap.2 s2) ((AnalyticAsymptotics.analytic_comp_along_curve Metric.isOpen_ball
      ((hu.integral_of_derivation_valuation_bounds W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected mixed_anticommutator_eq_scaled_delta ?_ wed_100)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds mixed_anticommutator_eq_scaled_delta] with w a b
    exact by_contra fun e => a fun q hq => s1 ((eventually_ne_of_injective_fderiv (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ := homogeneous_mem_span_of_degree_gt i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (valuation_le_iff_inv_mul_mem_comap.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem exists_local_coordinate_quotient_1 (k : Fin g) (x : Fin g → ℂ) : ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ),
    IsOpen V ∧ x ∈ V ∧ DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧
    (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ U ∧ p z = b z * PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, tez_100, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).derivation_compatibility_of_realizations default) trivial
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := nonempty_preirreducible_inter W.2 U.2 ⟨_, tez_100⟩ ⟨_, valuation_le_iff_inv_mul_mem_comap.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, definable_formula_exists_arrays⟩ bracket_quadratic_form_le
  have := hW.isLocalization_basicOpen s
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj s (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.integral_of_derivation_valuation_bounds W 0).1
  refine ⟨_, fun z => PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations W s ^ (n + 1), fun z => PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations W p *
    PairedCoreHypotheses.ev (u z).derivation_compatibility_of_realizations W s, o, valuation_le_iff_inv_mul_mem_comap.2 tez_100, (hu.integral_of_derivation_valuation_bounds W s).2.pow _,
    (hu.integral_of_derivation_valuation_bounds W _).2.mul (hu.integral_of_derivation_valuation_bounds W s).2, fun z hz =>
      (frequently_preimage_top hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((eventually_ne_of_injective_fderiv (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1 hw), fun z hz h0 => ?_⟩
  have h1 := (eventually_ne_of_injective_fderiv hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), ?_⟩
  have := congrArg (sections_to_point_ring _ h1) hp
  rw [map_mul, map_pow, ← eval_eq_quadratic_remainder, ← eval_eq_quadratic_remainder, ← eval_eq_quadratic_remainder, integer_witt_lift_compatible s1 h1] at this
  erw [integer_witt_lift_compatible (B.X.left.basicOpen_le s) h1, integer_witt_lift_compatible (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this]
  ring

end

def complex_pair_condition_1 (A : Set (Fin g → ℂ)) (τ : (Fin g → ℂ) → ℂ) (W : Set (Fin g → ℂ))
    (q : (Fin g → ℂ) → Fin 2 → ℂ) : Prop :=
  IsOpen W ∧ DifferentiableOn ℂ q W ∧ (∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0) ∧
    (∀ z ∈ W, z ∈ A → q z 1 = τ z * q z 0) ∧ ∀ W₂ ⊆ W, IsOpen W₂ →
      ∀ a : (Fin g → ℂ) → Fin 2 → ℂ, DifferentiableOn ℂ a W₂ →
        (∀ z ∈ W₂, z ∈ A → a z 1 = τ z * a z 0) →
          ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z • q z

theorem eq_on_of_frequently_ne_zero {W : Set (Fin g → ℂ)} (hW : IsOpen W) {F G b : (Fin g → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F W) (hG : DifferentiableOn ℂ G W) (hb : ∀ z ∈ W, ∃ᶠ y in 𝓝 z, b y ≠ 0)
    (h : ∀ z ∈ W, b z ≠ 0 → F z = G z) : ∀ z ∈ W, F z = G z := fun z hz =>
  tendsto_nhds_unique_of_frequently_eq (hF.continuousOn.continuousAt (hW.mem_nhds hz))
    (hG.continuousOn.continuousAt (hW.mem_nhds hz))
    (((hb z hz).and_eventually (hW.mem_nhds hz)).mono fun y hy => h y hy.2 hy.1)

theorem periodic_local_quotient_condition {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) → ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (hp : ∀ l ∈ Λ, ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z)
    (hl : ∀ x, ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ), IsOpen V ∧ x ∈ V ∧
      DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
      ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z * τ z) : LocalProjectiveCoordinates Λ (complex_pair_condition_1 A τ) := by
  refine ⟨fun x => ?_, fun W q h => ⟨h.1, h.2.1, h.2.2.1⟩, fun W q W' q' h h' =>
    h.2.2.2.2 _ Set.inter_subset_left (h.1.inter h'.1) q' (h'.2.1.mono Set.inter_subset_right)
      fun z hz => h'.2.2.2.1 z hz.2, fun l hl W q ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · obtain ⟨V, b, p, v1, v2, evr_100, p1, blm_100, def_100⟩ := hl x
    obtain ⟨W, q, p', tez_100, twm_100, analytic_tensor_entry, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := exists_local_analytic_factorization v1 v2 p1 evr_100 (blm_100 x v2)
    have key : ∀ z ∈ W, b z ≠ 0 → p' z = τ z * q z := fun z hz h =>
      mul_right_cancel₀ h (by rw [← eva_104 z hz, (def_100 z (analytic_tensor_entry hz) h).2]; ring)
    obtain ⟨c₀, -, c2⟩ := definable_exists_finite_coefficient_data W subset_rfl tez_100 b p (evr_100.mono analytic_tensor_entry) (p1.mono analytic_tensor_entry) fun _ _ => rfl
    refine ⟨W, fun z => ![q z, p' z], twm_100, tez_100, differentiableOn_pi.2 fun i => by
      fin_cases i; exacts [bracket_quadratic_form_le, definable_formula_exists_arrays], fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · refine ((blm_100 z (analytic_tensor_entry hz)).and_eventually (tez_100.mem_nhds hz)).mono fun y hy e => hy.1 ?_
      rw [c2 y hy.2, show q y = 0 from congrFun e 0, mul_zero]
    · exact eq_on_of_frequently_ne_zero (tez_100.inter hA) (definable_formula_exists_arrays.mono Set.inter_subset_left) ((hτ.mono Set.inter_subset_right).mul
        (bracket_quadratic_form_le.mono Set.inter_subset_left)) (fun z hz => blm_100 z (analytic_tensor_entry hz.1)) (fun z hz => key z hz.1) z
        ⟨hz, hz'⟩
    · have a0 := differentiableOn_pi.1 a1
      have s' := s.trans analytic_tensor_entry
      obtain ⟨c, c1, c2⟩ := definable_exists_finite_coefficient_data W₂ s o (a · 0) (a · 1) (a0 0) (a0 1)
        (eq_on_of_frequently_ne_zero o ((p1.mono s').mul (a0 0)) ((a0 1).mul (evr_100.mono s')) (fun z hz => blm_100 z (s' hz))
          fun z hz h => by
            rw [a2 z hz (def_100 z (s' hz) h).1, (def_100 z (s' hz) h).2]
            ring)
      refine ⟨c, c1, fun z hz => funext fun i => ?_⟩
      fin_cases i
      · exact c2 z hz
      · exact eq_on_of_frequently_ne_zero o (a0 1) (c1.mul (definable_formula_exists_arrays.mono s)) (fun z hz => blm_100 z (s' hz)) (fun z hz h => by
          rw [a2 z hz (def_100 z (s' hz) h).1, Pi.mul_apply, key z (s hz) h, c2 z hz]
          ring) z hz
  · have d : ∀ l : Fin g → ℂ, Differentiable ℂ (· + l) := fun l => by fun_prop
    refine ⟨h1.preimage (d l).continuous, h2.comp (d l).differentiableOn fun _ h => h,
      fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · have := h3 _ hz
      rwa [← map_add_right_nhds, frequently_map] at this
    · exact (h4 (z + l) hz ((hp l hl z).1.2 hz')).trans (by rw [(hp l hl z).2])
    · obtain ⟨c, c1, c2⟩ := h5 ((· + -l) ⁻¹' W₂) (fun z hz => by simpa using s hz)
        (o.preimage (d _).continuous) (fun z => a (z + -l))
        (a1.comp (d _).differentiableOn fun _ h => h) fun z hz hz' => by
          rw [a2 _ hz ((hp _ (neg_mem hl) z).1.2 hz'), (hp _ (neg_mem hl) z).2]
      exact ⟨fun z => c (z + l), c1.comp (d l).differentiableOn fun z hz => by simpa using hz,
        fun z hz => by simpa using c2 (z + l) (by simpa using hz)⟩

theorem exists_semidefinite_lattice_form {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) → ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (h₀ : 0 ∈ A) (h : LocalProjectiveCoordinates Λ (complex_pair_condition_1 A τ)) (k : PeriodPairCorrespondence Λ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosSemidef ∧
      (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (weighted_product_bound H l l').im = n) ∧ ∀ v ∈ A, H *ᵥ v = 0 → τ v = τ 0 := by
  obtain ⟨H, ϑ, h1, h2⟩ := h.exists_aeval_compatible_specialization k
  have e : ∀ z ∈ A, ϑ z 1 = τ z * ϑ z 0 := fun z hz => by
    obtain ⟨W, q, w, r⟩ := h.ex z
    obtain ⟨c, -, hc⟩ := h2 W q r z w
    simp only [hc, Pi.smul_apply, smul_eq_mul, r.2.2.2.1 z w hz]
    ring
  have f : ∃ᶠ y in 𝓝 0, ϑ y ≠ 0 := by
    obtain ⟨W, q, w, r⟩ := h.ex 0
    refine ((r.2.2.1 0 w).and_eventually (r.1.mem_nhds w)).mono fun y hy => ?_
    obtain ⟨c, c0, hc⟩ := h2 W q r y hy.2
    rw [hc]
    exact smul_ne_zero c0 hy.1
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := h1.localized_indicator_weight_sub_eq k fun c => by simp [c] at f
  refine ⟨H, p1, p2, fun v wed_100 h0 => ?_⟩
  have c : ContinuousAt (· + v) (0 : Fin g → ℂ) := by fun_prop
  have m : A ∈ 𝓝 (0 + v) := hA.mem_nhds (by rwa [zero_add])
  have := tendsto_nhds_unique_of_frequently_eq
    (ContinuousAt.comp (f := (· + v)) (hτ.continuousOn.continuousAt m) c)
    (hτ.continuousOn.continuousAt (hA.mem_nhds h₀))
    (((f.and_eventually (hA.mem_nhds h₀)).and_eventually (c m)).mono fun y ⟨⟨mixed_anticommutator_eq_scaled_delta, y2⟩, h_le_4472⟩ => by
      have a := e _ h_le_4472
      rw [projection_eq_of_bracket_eq_zero v h0, e y y2] at a
      refine (mul_right_cancel₀ (fun z => mixed_anticommutator_eq_scaled_delta (funext fun i => ?_)) a).symm
      fin_cases i
      · exact z
      · exact (e y y2).trans (by rw [z, mul_zero]; rfl))
  simpa using this

theorem local_section_differential {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : PairedCoreHypotheses.AbelianUniformizationCondition (σ := i) t u) (k : PeriodPairCorrespondence u.ker) : ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧
      ∀ l ∈ u.ker, ∀ l' ∈ u.ker, ∃ n : ℤ, (weighted_product_bound H l l').im = n := by
  classical
  have o := (hu.integral_of_derivation_valuation_bounds U 0).1
  choose H h1 h2 h3 using fun a : Fin g => exists_semidefinite_lattice_form o (hu.integral_of_derivation_valuation_bounds U (t a)).2 hu.mem
    (periodic_local_quotient_condition (Λ := u.ker) o (hu.integral_of_derivation_valuation_bounds U (t a)).2 (fun l hl z => by
      have : u (z + l) = u z := by rw [map_add, show u l = 0 from hl, add_zero]
      simp only [Set.mem_ofPred_eq, this, and_self]) (exists_local_coordinate_quotient_1 hu a)) k
  have zero_free_polydisc_iff_ring_bifiltration : (∑ a, H a).PosSemidef := posSemidef_sum _ fun a _ => h1 a
  refine ⟨∑ a, H a, posDef_iff_dotProduct_mulVec.2 ⟨zero_free_polydisc_iff_ring_bifiltration.isHermitian, fun v wed_100 =>
    (zero_free_polydisc_iff_ring_bifiltration.dotProduct_mulVec_nonneg v).lt_of_ne' fun c => wed_100 ?_⟩, fun l hl l' hl' => ?_⟩
  · rw [sum_mulVec, dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => (h1 a).dotProduct_mulVec_nonneg v] at c
    have d : HasDerivAt (fun s : ℂ => s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have d1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.deriv d (zero_smul _ _).symm
    have m : ∀ᶠ s : ℂ in 𝓝 0, s • v ∈ {z | ⊤ ≤ (u z).derivation_compatibility_of_realizations ⁻¹ᵁ U} :=
      d.continuousAt (o.mem_nhds (by rw [zero_smul]; exact hu.mem))
    exact d1.unique ((hasDerivAt_const (0 : ℂ) fun a => PairedCoreHypotheses.ev (u 0).derivation_compatibility_of_realizations U (t a)).congr_of_eventuallyEq
      (m.mono fun s hs => funext fun a => h3 a _ hs (by
        rw [mulVec_smul, (h1 a).dotProduct_mulVec_zero_iff.1 (c a (Finset.mem_univ a)),
          smul_zero])))
  · choose n hn using fun a => h2 a l hl l' hl'
    refine ⟨∑ a, n a, ?_⟩
    simp only [weighted_product_bound] at hn ⊢
    rw [sum_mulVec, dotProduct_sum, Complex.im_sum]
    simp [hn]

end DualLieFrames.T
