import P.MeasureEstimateOfContinuousGraph_M74162
import P.FieldRangeLeOfRatiosGenerate_M15538

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.IntegralScheme
open AbelianSetting_1 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open NumberFieldEmbeddings_1 (Com_100 polynomial_map_family_condition preserves_translated_thresholds_1)

section
variable {α β κ : Type}

theorem reduce_matrix_mul_1 [Fintype β] (n : ℕ+) (x : Matrix α β compatible_residues) (y : Matrix β κ compatible_residues) : pow_100 n (x * y) = pow_100 n x * pow_100 n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp compatible_residues.subtype)

theorem local_parameter_mod (n : ℕ+) (a : Matrix α β ℤ) : pow_100 n (local_parameter compatible_residues a) = local_parameter (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp compatible_residues.subtype) _

theorem matrix_eq_of_mul_vec_eq_2 [Fintype β] [DecidableEq β] {x y : Matrix α β compatible_residues} (h : ∀ n p, pow_100 n x *ᵥ p = pow_100 n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem cast_mul_vec_zmod (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (local_parameter R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem smul_eq_cast_mul_vec [Fintype α] [Fintype β] [DecidableEq β] {a : Matrix α β ℤ} {a' : Matrix β α ℤ} {δ : ℕ} (h : a' * a = δ • 1)
    {x : β → ℝ} {m : α → ℤ} (k : local_parameter ℝ a *ᵥ x = fun i => (m i : ℝ)) : δ • x = fun i => ((a' *ᵥ m) i : ℝ) := by
  have o : local_parameter ℝ (δ • (1 : Matrix β β ℤ)) = δ • (1 : Matrix β β ℝ) :=
    (map_nsmul (Int.castRingHom ℝ).mapMatrix δ 1).trans (congrArg (δ • ·) (map_one (Int.castRingHom ℝ).mapMatrix))
  rw [← cast_mul_vec_zmod, ← k, mulVec_mulVec, ← local_parameter_mul, h, o, smul_mulVec, one_mulVec]

theorem cast_mul_vec_div [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((local_parameter ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground_1} {A B : AbelianVariety_1 K} {g g' : ℕ} {e : Algebraic_1 →+* ℂ}

def ad (P : TranslatedThresholdFamily A) : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) := Additive.ofMul P

def induced_threshold_hom (f : A.toGrp ⟶ B.toGrp) : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph B) :=
  AddMonoidHom.mk' (fun P => ad (A := B) (P.hom ≫ f.hom.hom)) fun P Q => group_scheme_mul_comp_hom f P.hom Q.hom

theorem induced_hom_preserves_thresholds (f : A.toGrp ⟶ B.toGrp) : preserves_translated_thresholds_1 (induced_threshold_hom f) :=
  ⟨Limits.pullback.fst _ _ ≫ f.hom.hom.left, ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Over.w f.hom.hom))).trans Limits.pullback.condition, fun P s h _ => by
      rw [← Category.assoc, h]
      rfl⟩

theorem map_translated_family_smul (f : A.toGrp ⟶ B.toGrp) (s : Eff_100.compatible_group_actions K) (P : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)) :
    induced_threshold_hom f (s • P) = s • induced_threshold_hom f P :=
  Category.assoc (Eff_100.induced_scheme_morphism_1 _ (Eff_100.automorphism_fixes_base_map s)) P.hom f.hom.hom

theorem inj : Function.Injective (Eff_100.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ _) :=
  PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound (measure_estimate_of_continuous_graph A)) e rfl

variable {Φ : DifferentialGeneratingSystem A g} {Φ' : DifferentialGeneratingSystem B g'} {F : Com_100 (measure_estimate_of_continuous_graph A) e g} {F' : Com_100 (measure_estimate_of_continuous_graph B) e g'}
  {φ ψ : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph B)} {a : Matrix (polynomial_map_family_condition g') (polynomial_map_family_condition g) ℤ}

variable (Φ Φ' φ a) in
def coordinate_lift_compatibility : Prop := ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (local_parameter (ZMod n) a *ᵥ p)))

theorem uniformized_map_torsion (h : represents_uniformized_map F F' φ a)
    (t : ∀ (n : ℕ+) (m : polynomial_map_family_condition g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : polynomial_map_family_condition g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom) :
    coordinate_lift_compatibility Φ Φ' φ a := fun n p => by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, cast_mul_vec_div])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (cast_mul_vec_zmod (ZMod n) a m)).trans (t' n _))).symm)

theorem exists_computable_theta_level (Φ : DifferentialGeneratingSystem A g) (s : compatible_group_actions K) (n : ℕ+) (p) :
    exists_independent_descent s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (pow_100 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

theorem block_restriction_congruence (h : coordinate_lift_compatibility Φ Φ' φ a) (s : compatible_group_actions K) (k : ∀ P, φ (exists_independent_descent s • P) = exists_independent_descent s • φ P) :
    local_parameter compatible_residues a * Φ.L.ρ s = Φ'.L.ρ s * local_parameter compatible_residues a := matrix_eq_of_mul_vec_eq_2 fun n p => by
  have := k (ad (Φ.t n (ofAdd p)))
  rw [exists_computable_theta_level, h, h, exists_computable_theta_level] at this
  have : local_parameter (ZMod n) a *ᵥ pow_100 n (Φ.L.ρ s) *ᵥ p = pow_100 n (Φ'.L.ρ s) *ᵥ local_parameter (ZMod n) a *ᵥ p := (Φ'.exists_intertwining_endomorphism n).1 this
  rw [reduce_matrix_mul_1, reduce_matrix_mul_1, local_parameter_mod, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem ext_of_agree_on_generators (Φ : DifferentialGeneratingSystem A g) (h : preserves_translated_thresholds_1 φ) (k : preserves_translated_thresholds_1 ψ)
    (z : ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ψ (ad (Φ.t n (ofAdd p)))) : φ = ψ :=
  NumberFieldEmbeddings_1.eq_of_agree_on_torsion h k fun P t => by
    obtain ⟨n, n₀, hn⟩ := t.exists_nsmul_eq_zero
    obtain ⟨p, hp⟩ := ((Φ.exists_intertwining_endomorphism ⟨n, n₀⟩).2 P).2 hn
    have := z ⟨n, n₀⟩ p.toAdd
    rw [ofAdd_toAdd, hp] at this
    exact this

theorem map_smul_of_threshold_family (p : preserves_translated_thresholds_1 φ) (h : coordinate_lift_compatibility Φ Φ' φ a) (c : ∀ s, local_parameter compatible_residues a * Φ.L.ρ s = Φ'.L.ρ s * local_parameter compatible_residues a)
    (s : Eff_100.compatible_group_actions K) (P : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)) : φ (s • P) = s • φ P := by
  obtain ⟨s, rfl⟩ : ∃ s', exists_independent_descent s' = s := ⟨{ s.1 with commutes' := fun z => s.2 z z.2 }, rfl⟩
  have := ext_of_agree_on_generators Φ (PairedCoreHypotheses.arithmetic_polynomial_condition_5.commuting_lefschetz_conjugate p (exists_independent_descent s)⁻¹) p fun n q => by
    change (exists_independent_descent s)⁻¹ • φ ((exists_independent_descent s)⁻¹⁻¹ • _) = φ _
    rw [inv_inv, inv_smul_eq_iff, exists_computable_theta_level, h, h, exists_computable_theta_level, mulVec_mulVec, mulVec_mulVec, ← local_parameter_mod, ← reduce_matrix_mul_1, ← reduce_matrix_mul_1, c]
  have : (exists_independent_descent s)⁻¹ • φ ((exists_independent_descent s)⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
  rw [← this, inv_inv, smul_inv_smul]

theorem smul_eq_zero_of_mem_kernel (h : represents_uniformized_map F F' φ a) {δ : ℕ} (i : point_set_degree_condition a δ) {P : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)} (z : φ P = 0) : δ • P = 0 := by
  obtain ⟨-, a', ha⟩ := i
  obtain ⟨w, hw⟩ := F.exp_parameter_spec.surj (Eff_100.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl P)
  obtain ⟨x, rfl⟩ := F.flat_graded_frame.2.2 w
  have k := h P x hw.symm
  rw [z, map_zero] at k
  obtain ⟨m, hm⟩ := (F'.kernel _).1 k.symm
  have hx : local_parameter ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.flat_graded_frame.2.1 (hm.trans (by simp only [Complex.ofReal_intCast]))
  refine inj (e := e) ?_
  rw [map_nsmul, ← hw, ← map_nsmul, map_zero]
  refine (F.kernel _).2 ⟨a' *ᵥ m, ?_⟩
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext l
  have := congrArg Complex.ofReal (congrFun (smul_eq_cast_mul_vec ha hx) l)
  simpa only [Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast] using this

end TorsionPoints_1.P.IntegralScheme

open TorsionPoints_1.P.IntegralScheme CategoryTheory in
theorem TorsionPoints_1.P.geometric_field_of_polynomial_conditions (_ : TorsionPoints_1.multivariate_polynomial_condition_3) (lin : TorsionPoints_1.intermediate_field_elimination_condition_1) : TorsionPoints_1.geometric_field_condition_1 := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩
  have := A.proper
  have := A.integral
  have := B.proper
  have := B.integral
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  refine ⟨fun f => ?_, fun a ha => ?_, fun f f' a h h' => ?_, exists_group_morphism_mul AbelianSetting_1.Algebraic_1⟩
  · obtain ⟨a, c, r⟩ := l₂ _ (induced_hom_preserves_thresholds f)
    have m := uniformized_map_torsion r t t'
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s _ => block_restriction_congruence m s (map_translated_family_smul f _)⟩, m, fun δ i P hP => ?_⟩
    exact smul_eq_zero_of_mem_kernel r i (P := ad P) hP
  · obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
    have m := uniformized_map_torsion r t t'
    obtain ⟨f, hf⟩ := PairedCoreHypotheses.labelled_configuration_relation.exists_morphism_of_equivariant_abelian_hom (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound (measure_estimate_of_continuous_graph A)) (B := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound (measure_estimate_of_continuous_graph B)) (φ := φ)
      ⟨p, map_smul_of_threshold_family p m fun s => ha.2 s trivial⟩
    obtain ⟨u, hu⟩ := exists_group_hom_of_mul_on_points AbelianSetting_1.Algebraic_1 (G := A.toGrp) (H := B.toGrp) f fun P Q =>
      (hf (ad P + ad Q : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A))).symm.trans ((congrArg Eff_100.WittCoordinateLift.hom (φ.map_add (ad P) (ad Q))).trans
        (congrArg₂ (fun x y : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph B) => (x + y).hom) (hf (ad P)) (hf (ad Q))))
    refine ⟨u, fun n q => ?_⟩
    rw [hu]
    exact (hf (ad _)).symm.trans (m n q)
  · have := ext_of_agree_on_generators Φ (induced_hom_preserves_thresholds f) (induced_hom_preserves_thresholds f') fun n q => (h n q).trans (h' n q).symm
    exact hom_ext_of_underlying_eq (PairedCoreHypotheses.labelled_configuration_relation.lift_unique_1 (A := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound (measure_estimate_of_continuous_graph A)) (B := finite_place_sum.ControlledFiberMap.commuting_span_involution_bound (measure_estimate_of_continuous_graph B)) fun P => DFunLike.congr_fun this P)
