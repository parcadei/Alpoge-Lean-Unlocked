import P.CountableFieldGrowthEstimate_M70321
import P.BoundedPolynomialProjection_M35747
import P.ExistsAlgClosedValuationExtension_M54638

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.IntegralCoordinates_1
open Matrix NumberField finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField box_residue
open Subring (inclusion closure)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {W : LocalEvaluationField D C s K} {y : complex_coordinate_condition D.n ℝ} {S S' T : Subring W.F} {O O' : Subring ℂ}
  {L M M' d l N p : ℕ} {i : Fin (C.r 3)} {j j' : Fin W.n} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} {ι B : Type} [CommRing B]

theorem eqv_trans_1 {n : ℕ} {a b c : transform_compatible n ℚ} : Eqv p M a b → Eqv p M b c → Eqv p M a c := fun ⟨k, X, e⟩ ⟨k', Y, e'⟩ =>
  ⟨k + k', (p : ℤ) ^ k' • X + (p : ℤ) ^ k • Y, Matrix.ext fun i j => by
    have u := congrFun₂ e i j
    have w := congrFun₂ e' i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, map_apply, smul_eq_mul] at u w ⊢
    push_cast
    linear_combination (p : ℚ) ^ k' * u + (p : ℚ) ^ k * w⟩
theorem rat_cast_mem_algebraic_relation (r : ℚ) : (r : W.F) ∈ algebraic_relation_of_cofinite_specializations W.F ⊤ := ⟨r, trivial, map_ratCast _ r⟩
theorem le_action_of_rat_mem (h : ∀ r : ℚ, (r : W.F) ∈ T) : algebraic_relation_of_cofinite_specializations W.F ⊤ ≤ W.action_mem_iff T := weighted_sum_bound_1 fun c _ =>
  (Algebra.IsIntegral.isIntegral (R := ℚ) c).map_of_comp_eq ((Rat.castHom W.F).codRestrict T h) _ (Subsingleton.elim _ _)
theorem eval_mem_of_integrally_closed (o : W.NumberFieldGenerationBounds O L i T) (q : ∀ r : ℚ, (r : W.F) ∈ T) (f : ∀ l, W.f i l ∈ T) {F : Type} [Field F] [IsAlgClosed F] (ε : T →+* F)
    (k : Subfield F) (c : ∀ x, IsIntegral k x → x ∈ k) (m : ∀ l, ε ⟨_, f l⟩ ∈ k) (a : T) : ε a ∈ k := by
  obtain ⟨χ, e⟩ := period_coordinate_list.block_matrix_data.ext (inclusion (le_valuation_closure (S := T))) (fun b => let ⟨P, u, z⟩ := b.2
    ⟨P, u, Subtype.ext ((Polynomial.hom_eval₂ P _ (W.action_mem_iff T).subtype b).trans z)⟩) ε fun b u => by
      rw [show b = 0 from Subtype.ext (congrArg Subtype.val u :), map_zero]
  obtain ⟨h, hm, -, h0, hi, ha⟩ := exists_localization_containing_submodule o
  have z : W.Z ⊤ i ≤ W.action_mem_iff T := generated_space_le_of_mem (le_action_of_rat_mem q) fun l => le_valuation_closure (f l)
  have t : ∀ b : W.action_mem_iff T, b.1 ∈ W.action_mem_iff (W.Z ⊤ i) → χ b ∈ k := fun b u => c _ (integral_sub_eq_integral_diff z χ k.toSubring (fun r => by
    obtain ⟨x, w, v⟩ := generated_space_le_of_mem (S := (k.toSubring.comap χ).map (W.action_mem_iff T).subtype) (fun x w => ⟨⟨x, le_action_of_rat_mem q w⟩, c _ (integral_sub_eq_integral_diff
      (S := (Rat.castHom W.F).range) (fun _ ⟨r, v⟩ => v ▸ le_valuation_closure (q r)) χ k.toSubring (by
        rintro ⟨_, r, rfl⟩
        exact (eq_ratCast (χ.comp ((Rat.castHom W.F).codRestrict _ fun r => le_valuation_closure (q r))) r).symm ▸ SubfieldClass.ratCast_mem k r)
      (le_action_of_rat_mem (T := (Rat.castHom W.F).range) (fun r => ⟨r, rfl⟩) w)), rfl⟩) (fun l => ⟨inclusion le_valuation_closure ⟨_, f l⟩, Subring.mem_comap.2 (e _ ▸ m l), rfl⟩) r.2
    exact (Subtype.ext v : x = inclusion z r) ▸ Subring.mem_comap.1 w) u)
  obtain ⟨n, u⟩ := ha a.2
  have w := t (⟨h, closure_mono_of_le z hm⟩ ^ n * inclusion le_valuation_closure a) u
  have v : χ ⟨h, closure_mono_of_le z hm⟩ ≠ 0 := ((IsUnit.of_mul_eq_one ⟨_, closure_mono_of_le (sup_le le_valuation_closure (le_action_of_rat_mem q)) hi⟩
    (Subtype.ext (mul_inv_cancel₀ h0))).map χ).ne_zero
  rw [map_mul, map_pow, e] at w
  exact inv_mul_cancel_left₀ (pow_ne_zero n v) (ε a) ▸ mul_mem (inv_mem (pow_mem (t _ hm) n)) w
def Isr_100 (r : W.S j ≤ S) (e : Fin s.m → DualDerivationBasis S) : Prop :=
  ∀ (R : Type) [CommRing R] (φ : S →+* R) (δ : DualDerivationBasis R) a, δ (φ a) = ∑ l, δ (φ (inclusion r ((W.P j).t l))) * φ (e l a)
theorem Isr_100.eq {r : W.S j ≤ S} {e} (h : Isr_100 r e) {φ : S →+* B} {δ : DualDerivationBasis B} {l}
    (k : ∀ b, δ (φ (inclusion r ((W.P j).t b))) = if l = b then 1 else 0) (a) : δ (φ a) = φ (e l a) := by simp [h B φ δ a, k]

variable (j j') (α : ι → transform_compatible D.n ℚ) (ω : Alg_100)
structure SeparatingRingProjections (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : transform_compatible s.N B) (c' w : B) (δ : Fin s.m → DualDerivationBasis B) : Prop where
  inj : ∀ b, (∀ i, pr i b = 0) → b = 0
  m : ∀ i, (pr i).comp μ = S.subtype
  m' : ∀ i, (pr i).comp μ' = (W.π (α i) : W.F →+* W.F).comp S'.subtype
  com_124 : ∀ i, c.map (pr i) = W.c j j' (α i)
  monodromy_sup : ∀ i, pr i w = algebraMap _ _ ω
  dyadic_quadratic_valuation_bound : ∀ i l b, pr i (δ l b) = W.d j l (pr i b)
  un : c' * c.det = 1
def PlaneCurveParametrizationData (μ : S →+* B) (μ' : S' →+* B) (ρ : ℚ →+* B) (c : transform_compatible s.N B) (c' w : B) : Prop :=
  ∀ T : Subring B, (∀ a, μ a ∈ T) → (∀ a, μ' a ∈ T) → (∀ a, ρ a ∈ T) → (∀ a b, c a b ∈ T) → c' ∈ T → w ∈ T → ∀ b, b ∈ T
variable {j j' α ω} {pr : ι → B →+* W.F} {μ : S →+* B} {μ' : S' →+* B} {ρ : ℚ →+* B} {c : transform_compatible s.N B} {c' w : B} {δ : Fin s.m → DualDerivationBasis B}
  (A : W.LocalArithmeticCompatibility H N)
section
variable (z : SeparatingRingProjections j j' α ω pr μ μ' ρ c c' w δ) (i : ι)
include z
theorem SeparatingRingProjections.fg_adjoin_and_is_transcendence_basis : S ≤ (pr i).range ∧ W.pS (α i) S' ≤ (pr i).range ∧ ∀ r : ℚ, (r : W.F) ∈ (pr i).range :=
  ⟨fun a m => ⟨_, RingHom.congr_fun (z.m i) ⟨a, m⟩⟩, fun _ ⟨a, m, e⟩ => ⟨_, (RingHom.congr_fun (z.m' i) ⟨a, m⟩).trans e⟩,
    fun r => ⟨_, eq_ratCast ((pr i).comp ρ) r⟩⟩
theorem SeparatingRingProjections.le (g : PlaneCurveParametrizationData μ μ' ρ c c' w) (h : S ≤ T) (h' : W.pS (α i) S' ≤ T) (k : algebraic_relation_of_cofinite_specializations W.F ⊤ ≤ T) (u : ∀ a b, W.c j j' (α i) a b ∈ T)
    (u' : (W.c j j' (α i)).det⁻¹ ∈ T) : (pr i).range ≤ T := by
  rintro _ ⟨b, rfl⟩
  have e : pr i c' = (W.c j j' (α i)).det⁻¹ := eq_inv_of_mul_eq_one_left (by
    rw [← z.com_124, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_mul, z.un, map_one])
  refine g (T.comap (pr i)) (fun a => ?_) (fun a => ?_) (fun r => ?_) (fun a b => ?_) ?_ ?_ b <;> rw [Subring.mem_comap]
  exacts [(show pr i (μ a) = a from RingHom.congr_fun (z.m i) a) ▸ h a.2, h' ⟨a, a.2, (RingHom.congr_fun (z.m' i) a).symm⟩,
    k ⟨r, trivial, (map_ratCast _ r).trans (eq_ratCast ((pr i).comp ρ) r).symm⟩, (show pr i (c a b) = _ from congrFun₂ (z.com_124 i) a b) ▸ u a b, e ▸ u',
    k ⟨ω, trivial, (z.monodromy_sup i).symm⟩]
include A
variable (r : W.S j ≤ S) (r' : W.S j' ≤ S')
omit i in
theorem SeparatingRingProjections.derivation_compatibility_of_realizations (k : ∀ i, WeightedPullbackData D D d (α i)) : (W.P j).DifferentialLieComparison (μ.comp (inclusion r)) (W.P j') (μ'.comp (inclusion r')) δ c :=
  lie_comparison_of_projections z.inj z.dyadic_quadratic_valuation_bound ((isUnit_iff_isUnit_det c).2 (.of_mul_eq_one_right _ z.un)) fun i => by
    rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, z.m, z.m', z.com_124]; exact (A.hk j j' d _ (k i)).1
include r r'
theorem SeparatingRingProjections.frobenius_descent_of_stable (reg : independent_multiples_small_span_bound) (g : PlaneCurveParametrizationData μ μ' ρ c c' w) (k : WeightedPullbackData D D d (α i)) (o : W.NumberFieldGenerationBounds O L (W.i j) S) (o' : W.NumberFieldGenerationBounds O L (W.i j') S') :
    (pr i).range ≤ W.action_mem_iff (S ⊔ W.pS (α i) S' ⊔ algebraic_relation_of_cofinite_specializations W.F ⊤) ∧ W.NumberFieldGenerationBounds ⊤ (L * d ^ 2) (W.i j) (pr i).range := by
  obtain ⟨h, q⟩ := (reg D C s K W _ H N A j j').2.2 d _ k
  have e := inf_le_inf (arithmetic_family_mono_dvd (W := W) (mul_dvd_mul_right o.1.2 (d ^ 2))) (valuation_space_mono (sup_le_sup_right
    (sup_le_sup r (show W.pS (α i) _ ≤ W.pS (α i) _ from fun _ ⟨a, m, e⟩ => ⟨a, r' m, e⟩)) (algebraic_relation_of_cofinite_specializations W.F ⊤)))
  have t := le_inf_iff.1 (z.le i g (le_inf (o.2.1.trans (arithmetic_family_mono_dvd (dvd_mul_right _ _))) ((le_sup_left.trans le_sup_left).trans le_valuation_closure))
    (le_inf (fun _ ⟨a, m, e⟩ => e ▸ A.action_mem_scaled_family k (o'.2.1 m)) ((le_sup_right.trans le_sup_left).trans le_valuation_closure))
    (le_inf specialization_relation_le_arithmetic_family (le_sup_right.trans le_valuation_closure)) (fun a b => e ((q ⊤ h).1 a b).2) (by
      rw [← Ring.inverse_eq_inv, ← det_nonsing_inv]; exact two_sided_phase_product_identity fun a b => e ((q ⊤ h).1 a b).1))
  exact ⟨t.2, generation_bounds_weighted_pullback A k o o' (A.ne_zero_of_order_eq_one j) (A.ne_zero_of_order_eq_one j') (fun l => r' (A.indexed_value_mem l)) ⟨mul_pos o.1.1 (pow_pos k.1 2), o.1.2.mul_right _⟩
    (dvd_mul_right _ _) dvd_rfl (z.fg_adjoin_and_is_transcendence_basis i).1 (z.fg_adjoin_and_is_transcendence_basis i).2.1 t.1 t.2⟩
theorem SeparatingRingProjections.ev (g : PlaneCurveParametrizationData μ μ' ρ c c' w) (k : WeightedPullbackData D D d (α i)) {ε ε'} (h : W.WittCoordinateLift y ε) (h' : W.WittCoordinateLift (trdeg_of_independent_coordinate_polynomials (α i) y) ε') : ∃ x : B →+* ℂ,
    ε = x.comp μ ∧ ε' = x.comp μ' ∧ x w = ω ∧ W.E j' (trdeg_of_independent_coordinate_polynomials (α i) y) * intermediate_field_of_polynomial_hypotheses (α i) = c.map x * W.E j y := by
  have m := h.pow_mul_mem_of_span_mul_le
  obtain ⟨c₀, e, q⟩ := (A.hk j j' d _ k).2 y m (r.trans h.le) (r'.trans h'.le)
  obtain ⟨⟨G, u⟩, t, -⟩ := A.fr j' _ _ (h'.exists_residue_specialization r')
  obtain ⟨X, t⟩ := exists_commuting_isometry_fixing_base (t G u).1.1
  have n : c₀.det ≠ 0 := fun n => by
    have : G * c₀ * (W.E j y * intermediate_field_of_polynomial_hypotheses (α i)⁻¹ * X) = 1 := by
      rw [← t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, ← q, Matrix.mul_assoc G, Matrix.mul_assoc _ (intermediate_field_of_polynomial_hypotheses _), ← matrix_lift_mul_2,
        mul_inv_eq_one_of_weighted_pullback k, transform_single_one, Matrix.mul_one]
    simpa [n] using congrArg det this
  let extension_set_of_finset : transform_compatible s.N (W.L y) := of fun a b => ⟨_, (e a b).pow_mul_mem_of_span_mul_le⟩
  have v := (A.loc y m).2 extension_set_of_finset.det (by rw [RingHom.map_det, show (W.ev y).mapMatrix extension_set_of_finset = c₀ from Matrix.ext fun a b => (e a b).2.2]; exact n)
  rw [show extension_set_of_finset.det.1 = (W.c j j' (α i)).det from (W.L y).subtype.map_det extension_set_of_finset] at v
  obtain ⟨x, P⟩ : ∃ x : (pr i).range →+* ℂ, W.WittCoordinateLift y x := Exists.intro _ <| specialize_of_kernel_inclusion m (z.le i g h.le (fun _ ⟨a, b, e⟩ => e ▸ ((A.pull d _ k y m _ _).2 (h' ⟨a, b⟩)).pow_mul_mem_of_span_mul_le) (weighted_sum_bound_1 fun c _ => (A.eval_rational_period_map m c).pow_mul_mem_of_span_mul_le)
    (fun a b => (e a b).pow_mul_mem_of_span_mul_le) v)
  have P : ∀ b a, pr i b = a → W.IntegralMatrixHypotheses y a _ := fun b a e => (congrArg (W.IntegralMatrixHypotheses y · _) e).mp (P ((pr i).rangeRestrict b))
  exact ⟨x.comp (pr i).rangeRestrict, RingHom.ext fun a => (h a).lift_unique_of_jacobian (P _ _ (RingHom.congr_fun (z.m i) a)),
    RingHom.ext fun a => (h' a).lift_unique_of_jacobian ((A.pull d _ k y m _ _).1 (P _ _ (RingHom.congr_fun (z.m' i) a))), (P _ _ (z.monodromy_sup i)).lift_unique_of_jacobian (A.eval_rational_period_map m ω),
    q.trans (congrArg (· * _) (Matrix.ext fun a b => (e a b).lift_unique_of_jacobian (P _ _ (congrFun₂ (z.com_124 i) a b))))⟩
end
include A
theorem exists_monic_division_degree_bound (aev_100 : coordinate_ratio_analyticity_and_matrix_ode) (etale_reduction_of_etale_coordinates : specialization_differential_valuation) {r : W.S j ≤ S} (e : (inclusion r).Etale) : ∃ e, Isr_100 r e ∧ ∀ l (a : S), W.d j l a = e l a := by
  obtain ⟨⟨e, h⟩, k⟩ := aev_100 _ _ _ ((((etale_reduction_of_etale_coordinates _ _ _ (A.exists_unique_adic_variable_lift j).1).2.2.2.1 S (inclusion r)).1).2 e)
  have t : Isr_100 r e := fun R _ φ δ => (k e h).2 R φ _ (projection_arithmetic_compatible φ δ)
  exact ⟨e, t, fun l => t.eq (φ := S.subtype) fun b => ((A.exists_unique_adic_variable_lift j).2.2.2.1 l _).symm.trans (by
    rw [((A.exists_unique_adic_variable_lift j).2.1.dt l b).1]; split_ifs <;> rfl)⟩
theorem exists_common_pullback_ring (k : ∀ i, WeightedPullbackData D D d (α i)) (r : W.S j ≤ S) (r' : W.S j' ≤ S') (h : ∀ l, ∀ a : S, W.d j l a ∈ S) {e} (h' : Isr_100 r' e) {n : ℕ}
    (n0 : n ≠ 0) (o : ω ^ n = 1) : ∃ (B : Type) (_ : CommRing B) (pr : ι → B →+* W.F) (μ : S →+* B) (μ' : S' →+* B), ∃ ρ c c' w δ,
      SeparatingRingProjections j j' α ω pr μ μ' ρ c c' w δ ∧ PlaneCurveParametrizationData μ μ' ρ c c' w := by
  choose δ hδ using fun l => exists_coordinatewise_derivation (W.d j l) ι
  let μ : S →+* ι → W.F := RingHom.pi fun _ => S.subtype
  let μ' : S' →+* ι → W.F := RingHom.pi fun i => (W.π (α i) : W.F →+* W.F).comp S'.subtype
  let ρ : ℚ →+* ι → W.F := RingHom.pi fun _ => Rat.castHom _
  let c : transform_compatible s.N (ι → W.F) := of fun a b i => W.c j j' (α i) a b
  let c' : ι → W.F := fun i => (W.c j j' (α i)).det⁻¹
  let w : ι → W.F := fun _ => algebraMap _ _ ω
  have z : SeparatingRingProjections j j' α ω (Pi.evalRingHom _) μ μ' ρ c c' w δ := ⟨fun _ => funext, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun i l b => hδ l b i, funext fun i => (congrArg (c' i * ·) ((Pi.evalRingHom (fun _ => W.F) i).map_det c)).trans
      (inv_mul_cancel₀ ((isUnit_iff_isUnit_det _).1 (A.hk j j' d _ (k i)).1.lie.1).ne_zero)⟩
  let 𝒯 : Set (Subring (ι → W.F)) := {T | (∀ a, μ a ∈ T) ∧ (∀ a, μ' a ∈ T) ∧ (∀ a, ρ a ∈ T) ∧ (∀ a b, c a b ∈ T) ∧ c' ∈ T ∧ w ∈ T}
  have t : sInf 𝒯 ∈ 𝒯 := ⟨fun a => Subring.mem_sInf.2 fun _ u => u.1 a, fun a => Subring.mem_sInf.2 fun _ u => u.2.1 a,
    fun a => Subring.mem_sInf.2 fun _ u => u.2.2.1 a, fun a b => Subring.mem_sInf.2 fun _ u => u.2.2.2.1 a b,
    Subring.mem_sInf.2 fun _ u => u.2.2.2.2.1, Subring.mem_sInf.2 fun _ u => u.2.2.2.2.2⟩
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction⟩ := t
  have st : ∀ l, definable_dist_of_norm (δ l) (sInf 𝒯) ∈ 𝒯 := fun l => by
    obtain ⟨u, v⟩ := derivations_mem_subring (A.exists_unique_adic_variable_lift j).2.1 (A.exists_unique_adic_variable_lift j).2.2.1.1 (z.derivation_compatibility_of_realizations A r r' k) (fun _ => t1 _) (fun _ => t2 _) integral_base_of_positive_level l
    have x : ∀ a, (∀ i, W.d j l (a i) = 0) → δ l a ∈ sInf 𝒯 := fun a q => (funext fun i => (hδ l a i).trans (q i) : δ l a = 0) ▸ zero_mem _
    refine ⟨fun a => ⟨t1 a, (funext (hδ l _) : δ l (μ a) = μ ⟨_, h l a⟩) ▸ t1 _⟩, fun a => ⟨t2 a, ?_⟩, fun a => ⟨matrix_submodule_bound_combined a, x _ fun i => ?_⟩,
      fun a b => ⟨integral_base_of_positive_level a b, v a b⟩, inverse_mem_differential_closure (two_sided_phase_product_identity fun a b => ⟨integral_base_of_positive_level a b, v a b⟩) valuation_of_lie_reduction_1 z.un, polynomial_criterion_of_valuation_reduction, x _ fun _ => derivation_root_unity_eq_zero _ n0 ?_⟩
    · rw [h' _ μ']; exact sum_mem fun b _ => mul_mem (u b) (t2 _)
    · exact (congrArg _ (Rat.cast_def a)).trans (by simp [Derivation.leibniz_div])
    · exact (map_pow _ ω n).symm.trans (o ▸ map_one _)
  choose δ' q using fun l => restrict_derivation (δ l) _ fun a m => (sInf_le (st l) m).2
  refine ⟨(sInf 𝒯 :), _, fun i => (Pi.evalRingHom _ i).comp (sInf 𝒯).subtype, μ.codRestrict _ t1, μ'.codRestrict _ t2, ρ.codRestrict _ matrix_submodule_bound_combined,
    of fun a b => ⟨_, integral_base_of_positive_level a b⟩, ⟨_, valuation_of_lie_reduction_1⟩, ⟨_, polynomial_criterion_of_valuation_reduction⟩, δ', ⟨fun _ u => Subtype.ext (funext u), fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i l b => (congrFun (q l b) i).trans (hδ l b i), Subtype.ext ((congrArg (c' * ·) ((sInf 𝒯).subtype.map_det _)).trans z.un)⟩,
    fun T a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack b => ?_⟩
  obtain ⟨b', u, v⟩ := sInf_le (show T.map (sInf 𝒯).subtype ∈ 𝒯 from ⟨fun a => ⟨_, a1 a, rfl⟩, fun a => ⟨_, a2 a, rfl⟩, fun a => ⟨_, a3 a, rfl⟩,
    fun a b => ⟨_, le_one_sub_inv_mul a b, rfl⟩, ⟨_, iterate_two_pow_le_ack, rfl⟩, _, iterate_ack_le_higher_ack, rfl⟩) b.2
  exact (Subtype.ext v : b' = b) ▸ u
variable [Fact p.Prime] {v : PadicComplexValuation p} (P : W.GoodReductionPrime N v)
include P
theorem SeparatingRingProjections.adjoin_generator_comparison (z : SeparatingRingProjections j j' α ω pr μ μ' ρ c c' w δ) (pt : ThetaDivisionTower) (eventually_analytic_orbit_relation : intermediate_field_matrix_condition_2) (commute_conj_iff : finite_place_condition_6) (r : W.EtaleChartExtension v.V L j S) (r' : W.EtaleChartExtension v.V L j' S')
    (cp : L.Coprime p) {e o α₀} {i : ι} (k : α i ∈ PolynomialListBounds v D L e o α₀) (op : W.NumberFieldGenerationBounds ⊤ M (W.i j) (pr i).range) (ε : (pr i).range →+* ℂ) {x}
    (hx : ε.comp (pr i).rangeRestrict = x) (h : ∀ (a : S) (b : Alg_100), a.1 = algebraMap _ _ b → x (μ a) = b)
    (h' : ∀ (a : S') (b : Alg_100), a.1 = algebraMap _ _ b → x (μ' a) = b) : ∃ β ∈ PolynomialListBounds v D L e o α₀, ∃ y, W.WittCoordinateLift y (x.comp μ) ∧
      W.WittCoordinateLift (trdeg_of_independent_coordinate_polynomials β y) (x.comp μ') ∧ W.E j' (trdeg_of_independent_coordinate_polynomials β y) * intermediate_field_of_polynomial_hypotheses β = c.map x * W.E j y := by
  obtain ⟨σ, y, t⟩ := (pt D C s K W _ H N A j).1 ⊤ M _ ε (r.le.trans (z.fg_adjoin_and_is_transcendence_basis i).1) op
  have m := t.pow_mul_mem_of_span_mul_le
  have m' := pullback_mem_domain k.1 m
  have t : ∀ b a, pr i b = a → W.IntegralMatrixHypotheses y a (σ.symm (x b)) := fun b a e => e ▸ hx ▸ t ((pr i).rangeRestrict b)
  have u : ∀ a : S, W.IntegralMatrixHypotheses y a (σ.symm (x (μ a))) := fun a => t _ _ (RingHom.congr_fun (z.m i) a)
  have u' : ∀ a : S', W.IntegralMatrixHypotheses (trdeg_of_independent_coordinate_polynomials (α i) y) a (σ.symm (x (μ' a))) := fun a => (A.pull _ _ k.1 y m _ _).1 (t _ _ (RingHom.congr_fun (z.m' i) a))
  have f : W.absolute_value_profile_condition S σ := fun b q => (σ.symm_apply_eq.1 ((u ⟨_, q⟩).lift_unique_of_jacobian (A.eval_rational_period_map m b))).symm.trans (h _ b rfl)
  have f' : W.absolute_value_profile_condition S' σ := fun b q => (σ.symm_apply_eq.1 ((u' ⟨_, q⟩).lift_unique_of_jacobian (A.eval_rational_period_map m' b))).symm.trans (h' _ b rfl)
  obtain ⟨_, _, _, k₀, c₀⟩ := (r.germ_rigidity_of_local_constancy σ).1 f
  obtain ⟨y', a, k₁, c₁⟩ := exists_compatible_conjugate_point k₀ r.exists_finite_valuation_neighborhood.1.1 r.exists_finite_valuation_neighborhood.1.2 m
  obtain ⟨_, a', k₂, c₂⟩ := exists_compatible_conjugate_point k₀ r.exists_finite_valuation_neighborhood.1.1 r.exists_finite_valuation_neighborhood.1.2 m'
  replace c₁ := conjugate_period_lattice_trans c₁ c₀
  replace c₂ := conjugate_period_lattice_trans c₂ c₀
  obtain ⟨v1, v2, -⟩ := eventually_analytic_orbit_relation D C σ _ _ y y' a k.1 k₁
  obtain ⟨β, h_loc_9736, transcendence_basis_specialization_step, rfl⟩ := v1 _ a' k₂
  have g : W.WittCoordinateLift y' (x.comp μ) := fun b => (congrArg _ (σ.apply_symm_apply _)).mp ((r.germ_rigidity_of_local_constancy σ).2 (.inl f) b b.2 y y' a _ k₁ c₁ (u b))
  have g' : W.WittCoordinateLift (trdeg_of_independent_coordinate_polynomials β y') (x.comp μ') := fun b =>
    (congrArg _ (σ.apply_symm_apply _)).mp ((r'.germ_rigidity_of_local_constancy σ).2 (.inl f') b b.2 _ _ a' _ k₂ c₂ (u' b))
  have fx := bounded_parameters_of_absolute_values A r.le f
  obtain ⟨c₀, e, q⟩ := (A.hk j j' _ _ h_loc_9736).2 y' g.pow_mul_mem_of_span_mul_le (r.le.trans g.le) (r'.le.trans g'.le)
  exact ⟨β, ⟨h_loc_9736, eqv_trans_1 ((v2 _ _ a' β k₂ transcendence_basis_specialization_step).2.2.1 p _ L rfl cp r.exists_finite_valuation_neighborhood.1.1 c₁ c₂) k.2.1,
    fun b => P.off σ _ _ β y y' a a' fx k.1 k₁ k₂ transcendence_basis_specialization_step (k.2.2 b)⟩, y', g, g', q.trans (congrArg (· * _) (Matrix.ext fun b b' =>
      ((e b b').lift_unique_of_jacobian ((commute_conj_iff D C s K W _ H N A j j' σ _ _ β y y' a a' fx k.1 k₁ k₂ transcendence_basis_specialization_step).2.1 b b' _ (t _ _ (congrFun₂ (z.com_124 i) b b')))).trans
        (σ.apply_symm_apply _)))⟩
omit A P
theorem is_unit_of_congruent_mod_prime (c : FilteredCoefficientConditions p B) {n : ℤ} (h : ¬ (p : ℤ) ∣ n) {b : B} (e : (p : B) ∣ b - n) : IsUnit b := by
  obtain ⟨u, w, t⟩ := ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 h).map (Int.castRingHom B)
  obtain ⟨r, e⟩ := e
  simp only [eq_intCast, Int.cast_natCast] at t
  refine isUnit_of_mul_isUnit_right (x := w) ?_
  convert Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self (p : B))) (w * r - u) using 1
  linear_combination t + w * e
theorem valuation_lt_one_of_div_mem {x : ℂ} (h : x / p ∈ v.V) : v.V.valuation x < 1 := by
  rw [← mul_div_cancel₀ x (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero : (p : ℂ) ≠ 0), map_mul]
  exact (mul_le_of_le_one_right' ((v.V.valuation_le_one_iff _).2 h)).trans_lt v.lt
def characteristic_locus (a : AnalyticLocalSection v C s L) (n : ℕ) (ζ : v.V) := {o : a.R × ℕ // o.1 ^ n = 1 ∧ ∀ x y E, a.power_series_evaluation_condition x y E → x o.1 = ζ ^ o.2}
include A P
theorem exists_chart_for_parameter_fiber (tendsto_of_completion_fixed : modular_matrix_condition_9) (sat : paired_representation_bounds_empty) {R : Type} [CommRing R] {δ : W.ModularDivisibilityData v L R} {a : AnalyticLocalSection v C s L} {ι : R →+* a.R} (h : BaseChangeCompatibility a δ ι) :
    IsDomain a.R ∧ CharZero a.R ∧ (∀ (b : 𝓞 K) (u : W.S δ.j), u.1 = W.κ b → v.V.valuation (b : K) = 1 → IsUnit (ι (δ.φ u))) ∧
    ∃ q : ℕ, q.Coprime p ∧ ∀ n (ζ : v.V), n ≠ 0 → q ∣ n → IsPrimitiveRoot ζ n → ∀ x : a.R →+* v.V, (∀ o : characteristic_locus a n ζ, x o.1.1 = ζ ^ o.1.2) →
      ∀ (b : δ.S) (c : Alg_100), b.1 = algebraMap _ _ c → (x (ι (δ.lam b)) : ℂ) = c := by
  obtain ⟨-, mollify_support_and_fderiv, exists_uniform_bound_of_bounded_displacement, ⟨f, exists_unique_adic_variable_lift, -⟩, -⟩ := (tendsto_of_completion_fixed p _ R _ P.pr.1 δ.transfer_invariant_valuation_predicate).2 a.R ι h.cp
  have := δ.transfer_invariant_valuation_predicate.2.2
  have := (RingEquiv.ofBijective _ exists_uniform_bound_of_bounded_displacement).symm.toMulEquiv.isDomain _
  have uniform_bound_self_adjoint_integral_matrix := (sat D C s K W _ H N A p v P L R δ a ι h).1
  obtain ⟨x₀, y₀, E₀, h_loc_18639, -⟩ := uniform_bound_self_adjoint_integral_matrix 1 fun u => one_ne_zero (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 u))
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := (valuation_nat_eq_one_of_comap_eq v x₀).charZero
  have ev : ∀ {x y E}, a.power_series_evaluation_condition x y E → ∀ b : δ.S, W.IntegralMatrixHypotheses y b (x (ι (δ.lam b))) := fun o => ((h.on _ _ _).1 o).1
  obtain ⟨q, cartier_operator_of_perfect_field, t⟩ := block_perturbation_estimate (A := v.V) h.cp.2.1 (.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 exists_unique_adic_variable_lift).2.2)
  refine ⟨mollify_support_and_fderiv, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, fun b u e w => ?_, q, cartier_operator_of_perfect_field, fun n ζ n0 ⟨m, e⟩ pr x k b c u => ?_⟩
  · obtain ⟨n, g⟩ := P.pr.2.2.2 _ (b : K).2 ((v.V.valuation_le_one_iff _).1 w.le)
    refine is_unit_of_congruent_mod_prime (n := n) h.cp.2.1 (fun ⟨m, e⟩ => (valuation_lt_one_of_div_mem ?_).ne w) (by_contra fun c => ?_)
    · convert add_mem g (intCast_mem _ m) using 1
      have : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 P.pr.1.ne_zero
      rw [e]; push_cast; field_simp; ring
    obtain ⟨x, y, E, o, c⟩ := uniform_bound_self_adjoint_integral_matrix _ c
    have r := ev o (inclusion δ.mul_mem_both.le u)
    refine (valuation_lt_one_of_div_mem g).ne (Eq.trans (congrArg _ ?_) ((v.V.valuation_eq_one_iff _).1 c))
    rw [map_sub, map_intCast, (A.eventually_scale_pow_mul_le r.1 b).lift_unique_of_jacobian (e ▸ r :)]
    rfl
  have : NeZero n := ⟨n0⟩
  have w : ∀ {x y E}, a.power_series_evaluation_condition x y E → (x (ι (δ.lam b)) : ℂ) = c := fun o => (ev o b).lift_unique_of_jacobian (u ▸ A.eval_rational_period_map (ev o b).1 c)
  refine (congrArg _ (t {x | ∃ y E, a.power_series_evaluation_condition x y E} x₀ x (fun _ => eq_zero_of_forall_pow_dvd P.pr.2.2.1.toIsHausdorff)
    (.of_ne_zero fun z => Nat.cast_ne_zero.2 P.pr.1.ne_zero (congrArg Subtype.val z : (p : ℂ) = 0)) (fun τ g r => ?_) _ ?_
    fun _ ⟨_, _, o⟩ => Subtype.ext ((w o).trans (w h_loc_18639).symm))).trans (w h_loc_18639)
  · have g : τ ^ n = 1 := by rw [e, pow_mul, g, one_pow]
    obtain ⟨i, -, z⟩ := pr.eq_pow_of_pow_eq_one (ξ := x₀ τ) (by rw [← map_pow, g, map_one])
    exact (k ⟨(τ, i), g, fun x y E o => (r x ⟨y, E, o⟩).trans z.symm⟩).trans z
  exact ((isAlgebraic_algHom_iff δ.S.subtype.toIntAlgHom Subtype.val_injective).1 (u ▸ ((IsFractionRing.isAlgebraic_iff ℤ ℚ Alg_100).2
    (Algebra.IsAlgebraic.isAlgebraic c)).algHom (algebraMap Alg_100 W.F).toIntAlgHom :)).algHom (ι.comp δ.lam).toIntAlgHom

end finite_scale_index.extended_lie_algebra.IntegralCoordinates_1
