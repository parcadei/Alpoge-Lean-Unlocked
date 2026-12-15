import P.MeasureEstimateOfContinuousGraph_M74162
import P.ResidueMatrixBound_M69575

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.EmbeddingParameters
open Matrix NumberFieldEmbeddings_1 Eff_100

variable {K : Equ_100} {A : Abe_100 K} {e : Alg_100 →+* ℂ} {g : ℕ} (F : Com_100 A e g)

theorem map_sub_sum_zsmul (N : ℕ+) (m m' : polynomial_map_family_condition g → ℤ) : F.torsion (fun i => m i / N) = F.torsion (fun i => m' i / N) ↔
    (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have := F.exponent_comparison 1 N m m'
  rwa [one_smul, map_one, Matrix.map_one _ rfl rfl, one_mulVec] at this

def local_component_lifting (N : ℕ+) : (polynomial_map_family_condition g → ZMod N) →+ Eff_100.TranslatedThresholdFamily A := .mk' (fun p => F.torsion fun i => ((p i).cast : ℤ) / N) fun a b =>
  ((map_sub_sum_zsmul F N _ fun i => (a i).cast + (b i).cast).2 (funext fun i => by simp)).trans
    ((congrArg F.torsion (funext fun i => by rw [Int.cast_add, add_div]; rfl)).trans (F.torsion.map_add _ _))

theorem local_lift_eq_torsion (N : ℕ+) (m : polynomial_map_family_condition g → ℤ) : local_component_lifting F N (fun i => m i) = F.torsion fun i => m i / N :=
  (map_sub_sum_zsmul F N _ m).2 (funext fun i => by simp)

theorem injective_local_lift (N : ℕ+) : Function.Injective (local_component_lifting F N) := fun a b h => by simpa using (map_sub_sum_zsmul F N _ _).1 h

theorem local_component_lifting_equivariant (s : Eff_100.compatible_group_actions K) (N : ℕ+) (p : polynomial_map_family_condition g → ZMod N) : s • local_component_lifting F N p = local_component_lifting F N ((F.law s).map (· N) *ᵥ p) :=
  (F.exponent_comparison s N _ _).2 (by simp)

theorem exists_local_component_lifting_of_torsion (N : ℕ+) (R : Eff_100.TranslatedThresholdFamily A) (o : (N : ℕ) • R = 0) : ∃ p, local_component_lifting F N p = R := by
  have inj : Function.Injective (WittCoordinateLift.map A (i := algebraMap K Alg_100) e rfl) := PairedCoreHypotheses.point_map_injective (finite_place_sum.ControlledFiberMap.commuting_span_involution_bound A) e rfl
  obtain ⟨z, hz⟩ := F.exp_parameter_spec.surj (WittCoordinateLift.map A e rfl R)
  obtain ⟨m, q⟩ := (F.kernel ((N : ℕ) • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, o, map_zero])
  refine ⟨fun i => m i, inj ?_⟩
  rw [local_lift_eq_torsion, F.map_torsion, ← hz]
  refine congrArg F.exp (nsmul_right_injective N.ne_zero ?_)
  beta_reduce
  rw [q, ← mulVec_smul]
  exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])

theorem cyclotomic_exponents_compatible (s : Eff_100.compatible_group_actions K) (i j : polynomial_map_family_condition g) : F.law s i j ∈ compatible_residues := by
  simp only [compatible_residues, Subring.mem_iInf]
  rintro N N' ⟨c, h⟩
  have c0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h ▸ N'.ne_zero))
  have d : ∀ m : polynomial_map_family_condition g → ℤ, F.torsion (fun i => m i / N) = c • F.torsion fun i => m i / N' := fun m => by
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, h, Nat.cast_mul]; field_simp)
  have u : ∀ n : ℕ+, (fun i => ((Pi.single j 1 : polynomial_map_family_condition g → ℤ) i : ZMod n)) = Pi.single j 1 := fun n => funext fun i => by
    simp [Pi.single_apply]
  have a := (F.exponent_comparison s N' (Pi.single j 1) fun i => (F.law s i j N').cast).2 (by rw [u, mulVec_single_one]; exact funext fun i => by simp)
  have b := (F.exponent_comparison s N (Pi.single j 1) fun i => (F.law s i j N').cast).1 (by rw [d, d, smul_comm, a])
  rw [u, mulVec_single_one] at b
  exact ((congrFun b i).trans (ZMod.intCast_cast _)).symm

end TorsionPoints_1.P.EmbeddingParameters

open TorsionPoints_1.P.EmbeddingParameters CategoryTheory MonObj Multiplicative in
theorem TorsionPoints_1.P.exists_homogeneous_of_bounded_polynomial (_ : TorsionPoints_1.multivariate_polynomial_condition_3) : TorsionPoints_1.dehomogenization_coeff_spec_1 := by
  intro K _ A _ e
  obtain ⟨F⟩ := ((NumberFieldEmbeddings_1.residue_matrix_bound_1 K).2 (measure_estimate_of_continuous_graph A) e).1
  let h : Multiplicative (Eff_100.TranslatedThresholdFamily (measure_estimate_of_continuous_graph A)) →* TranslatedThresholdFamily A := .mk' (fun P => P.toAdd.hom) fun _ _ => rfl
  have hi : Function.Injective h := fun _ _ p => p
  let r : compatible_group_actions K → Matrix (SiegelGeometry.power_series_order_ideal A.relative_dimension_eq_one) (SiegelGeometry.power_series_order_ideal A.relative_dimension_eq_one) compatible_residues := fun s => .of fun i j => ⟨F.law (exists_independent_descent s) i j, cyclotomic_exponents_compatible F _ i j⟩
  have real_imag_entry_realizations := Matrix.map_injective (m := SiegelGeometry.power_series_order_ideal A.relative_dimension_eq_one) (n := SiegelGeometry.power_series_order_ideal A.relative_dimension_eq_one) (f := compatible_residues.subtype) Subtype.val_injective
  refine ⟨⟨⟨F.complex, ⟨⟨r, real_imag_entry_realizations (F.law.map_one.trans (Matrix.map_one _ rfl rfl).symm)⟩, fun s t =>
    real_imag_entry_realizations ((F.law.map_mul (exists_independent_descent s) (exists_independent_descent t)).trans (Matrix.map_mul (f := compatible_residues.subtype) (L := r s) (M := r t)).symm)⟩⟩,
    fun n => h.comp (AddMonoidHom.toMultiplicative (local_component_lifting F n)), fun n => ⟨hi.comp (injective_local_lift F n), fun P => ⟨?_, fun o => ?_⟩⟩,
    fun s n p => .trans (Over.OverMorphism.ext rfl) (congrArg Eff_100.WittCoordinateLift.hom (local_component_lifting_equivariant F (exists_independent_descent s) n p))⟩,
    F, rfl, fun _ => rfl, fun n m => congrArg Eff_100.WittCoordinateLift.hom (local_lift_eq_torsion F n m)⟩
  · rintro ⟨p, rfl⟩
    rw [← map_pow, show p ^ (n : ℕ) = 1 from funext fun i => show (n : ℕ) • p.toAdd i = 0 by simp, map_one]
  · obtain ⟨p, q⟩ := exists_local_component_lifting_of_torsion F n (Additive.ofMul P) (hi ((h.map_pow (ofAdd (Additive.ofMul P)) n).trans (o.trans h.map_one.symm)))
    exact ⟨ofAdd p, congrArg Eff_100.WittCoordinateLift.hom q⟩
