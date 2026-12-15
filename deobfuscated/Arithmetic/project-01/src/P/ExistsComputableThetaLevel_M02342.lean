import P.MeasureEstimateOfContinuousGraph_M74162

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.lie_subspace_compatible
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

theorem cast_mul_vec_div [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((local_parameter ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground_1} {A B : AbelianVariety_1 K} {g g' : ℕ} {e : Algebraic_1 →+* ℂ}

def ad (P : TranslatedThresholdFamily A) : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) := Additive.ofMul P

theorem inj : Function.Injective (Eff_100.WittCoordinateLift.map (measure_estimate_of_continuous_graph A) e rfl : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ _) :=
  PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound (measure_estimate_of_continuous_graph A)) e rfl

variable {Φ : DifferentialGeneratingSystem A g} {Φ' : DifferentialGeneratingSystem B g'} {F : Com_100 (measure_estimate_of_continuous_graph A) e g} {F' : Com_100 (measure_estimate_of_continuous_graph B) e g'}
  {φ : Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A) →+ Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph B)} {a : Matrix (polynomial_map_family_condition g') (polynomial_map_family_condition g) ℤ}

theorem uniformized_map_torsion (h : represents_uniformized_map F F' φ a)
    (t : ∀ (n : ℕ+) (m : polynomial_map_family_condition g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : polynomial_map_family_condition g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom)
    (n : ℕ+) (p : polynomial_map_family_condition g → ZMod n) :
    φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (local_parameter (ZMod n) a *ᵥ p))) := by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, cast_mul_vec_div])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (cast_mul_vec_zmod (ZMod n) a m)).trans (t' n _))).symm)

theorem exists_computable_theta_level (Φ : DifferentialGeneratingSystem A g) (s : compatible_group_actions K) (n : ℕ+) (p) :
    exists_independent_descent s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (pow_100 n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

end TorsionPoints_1.P.lie_subspace_compatible

open TorsionPoints_1.P.lie_subspace_compatible Matrix Multiplicative in
theorem TorsionPoints_1.P.exists_spanning_field_generators (_ : TorsionPoints_1.multivariate_polynomial_condition_3) (lin : TorsionPoints_1.intermediate_field_elimination_condition_1) : TorsionPoints_1.parametric_polynomial_field_continuity := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩ s a ha
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
  obtain ⟨a', c, r'⟩ := l₂ _ (PairedCoreHypotheses.arithmetic_polynomial_condition_5.commuting_lefschetz_conjugate p (exists_independent_descent s))
  refine ⟨a', ⟨by rw [j, j']; exact c, fun x hx => ?_⟩, matrix_eq_of_mul_vec_eq_2 fun n q => ?_⟩
  · obtain rfl := Subgroup.mem_bot.1 hx
    simp
  · have h1 := uniformized_map_torsion r' t t' n (pow_100 n (Φ.L.ρ s) *ᵥ q)
    rw [← exists_computable_theta_level Φ s n q] at h1
    change exists_independent_descent s • φ ((exists_independent_descent s)⁻¹ • exists_independent_descent s • ad (Φ.t n (ofAdd q))) = _ at h1
    rw [inv_smul_smul, uniformized_map_torsion r t t', exists_computable_theta_level] at h1
    have k := (Φ'.exists_intertwining_endomorphism n).1 h1
    rw [reduce_matrix_mul_1, reduce_matrix_mul_1, local_parameter_mod, local_parameter_mod, ← mulVec_mulVec, ← mulVec_mulVec]
    exact k
