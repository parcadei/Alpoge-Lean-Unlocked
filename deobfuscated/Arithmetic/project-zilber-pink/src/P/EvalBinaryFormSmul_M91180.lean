import P.PolynomialBoundTransform_M43338
import P.MapNormAdjoinRoot_M33800
import P.BinaryWeightEqSum_M62534
import P.FgAdjoinAndIsTranscendenceBasis_M04365

noncomputable section
namespace w_arith.D.CharacteristicPhaseAction
open NumberField Polynomial

section Substitution
variable {K : Type} [Field K]

def affine_substitution_1 (m j : K) : OrthogonalTripotentDecomposition K →ₐ[K] OrthogonalTripotentDecomposition K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

@[simp] theorem transformed_variable_eq_scaled_difference (m j : K) :
    affine_substitution_1 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [affine_substitution_1]

@[simp] theorem affine_substitution_second_variable (m j : K) :
    affine_substitution_1 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [affine_substitution_1]

@[simp] theorem affine_substitution_const (m j c : K) : affine_substitution_1 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [affine_substitution_1]

def affine_substitution (m j : K) : OrthogonalTripotentDecomposition K →ₐ[K] OrthogonalTripotentDecomposition K :=
  MvPolynomial.aeval ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

def affine_substitution_equiv {m : K} (hm : m ≠ 0) (j : K) : OrthogonalTripotentDecomposition K ≃ₐ[K] OrthogonalTripotentDecomposition K :=
  AlgEquiv.ofAlgHom (affine_substitution_1 m j) (affine_substitution m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : OrthogonalTripotentDecomposition K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [affine_substitution, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, affine_substitution_const, transformed_variable_eq_scaled_difference,
          affine_substitution_second_variable]
        linear_combination (MvPolynomial.X 0 : OrthogonalTripotentDecomposition K) * h
      · simp only [affine_substitution, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, affine_substitution_const,
          affine_substitution_second_variable]
        linear_combination (MvPolynomial.X 1 : OrthogonalTripotentDecomposition K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : OrthogonalTripotentDecomposition K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, transformed_variable_eq_scaled_difference, AlgHom.coe_id, id_eq]
        simp only [affine_substitution, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : OrthogonalTripotentDecomposition K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, affine_substitution_second_variable, AlgHom.coe_id, id_eq]
        simp only [affine_substitution, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : OrthogonalTripotentDecomposition K) * h)

theorem auxiliary_subst_eq_affine {m : K} (hm : m ≠ 0) (j : K) (p : OrthogonalTripotentDecomposition K) :
    affine_substitution_equiv hm j p = affine_substitution_1 m j p := rfl

theorem homogeneous_affine_substitution (m j : K) {p : OrthogonalTripotentDecomposition K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (affine_substitution_1 m j p).IsHomogeneous n := by
  have h := hp.aeval (![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1] : Fin 2 → OrthogonalTripotentDecomposition K) (n := 1) (by
      intro i
      fin_cases i
      · have e : MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) =
            MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C (-(m * j)) * MvPolynomial.X (1 : Fin 2) := by
          simp only [map_neg, map_mul]; ring
        simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
        exact (homogeneous_const_mul (MvPolynomial.isHomogeneous_X K 0) m).add
          (homogeneous_const_mul (MvPolynomial.isHomogeneous_X K 1) _)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact homogeneous_const_mul (MvPolynomial.isHomogeneous_X K 1) m)
  rw [one_mul] at h
  exact h

theorem eval_affine_substitution (m j : K) (x z : K) (p : OrthogonalTripotentDecomposition K) :
    MvPolynomial.eval ![x, z] (affine_substitution_1 m j p) = MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih]
    fin_cases i <;> simp

theorem pderiv_affine_substitution (m j : K) (p : OrthogonalTripotentDecomposition K) :
    MvPolynomial.pderiv 0 (affine_substitution_1 m j p) = MvPolynomial.C m * affine_substitution_1 m j (MvPolynomial.pderiv 0 p) ∧
    MvPolynomial.pderiv 1 (affine_substitution_1 m j p) = MvPolynomial.C m * affine_substitution_1 m j (MvPolynomial.pderiv 1 p) -
      MvPolynomial.C (m * j) * affine_substitution_1 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    obtain ⟨h_arg_3724, ih1⟩ := ih
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, h_arg_3724, ih1]
    fin_cases i
    · simp only [Fin.zero_eta, transformed_variable_eq_scaled_difference, MvPolynomial.pderiv_X, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, affine_substitution_const]
      simp [Pi.single_apply]
      constructor <;> ring
    · simp only [Fin.mk_one, affine_substitution_second_variable, MvPolynomial.pderiv_X, map_mul, Derivation.leibniz,
        smul_eq_mul, MvPolynomial.pderiv_C, affine_substitution_const]
      simp [Pi.single_apply]
      constructor <;> ring

end Substitution

section Transform
variable {K : Type} [Field K]

omit [Field K] in
theorem eval_binary_form_smul {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := hp (MvPolynomial.mem_support_iff.1 he)
  rw [binary_weight_eq_sum] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow]
  rw [← h, pow_add]
  ring

theorem eval_weighted_scale {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have nonnegative_scale_3 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [eval_binary_form_smul (hG.hom i nonnegative_scale_3), mul_pow, ← pow_mul]
  have e : a * N = a * (N - i) + a * i := by rw [← mul_add, Nat.sub_add_cancel nonnegative_scale_3]
  rw [e, pow_add]
  ring

theorem coeff_pderiv_1 (i : Fin 2) (G : (OrthogonalTripotentDecomposition K)[X]) (n : ℕ) :
    (exists_monic_division_degree_bound i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [exists_monic_division_degree_bound, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' G.support n]
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero]

theorem specialize_affine_substitution (G : (OrthogonalTripotentDecomposition K)[X]) (α β m j : K) (lam : OrthogonalTripotentDecomposition K) :
    specialize_bivariate_coeffs_2 (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * affine_substitution_1 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (specialize_bivariate_coeffs_2 G α β lam).map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) := by
  ext1 n
  simp only [specialize_bivariate_coeffs_2, coeff_add, coeff_C_mul, coeff_pderiv_1, coeff_map, coeff_derivative, RingHom.coe_coe]
  rw [(pderiv_affine_substitution m j (G.coeff n)).1, (pderiv_affine_substitution m j (G.coeff n)).2]
  simp only [map_mul, map_add, map_pow, affine_substitution_const, map_natCast, map_one]
  ring

omit [Field K] in
theorem dvd_norm_unit_mul_iff {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u) (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem affine_substitution_variable_homogeneous (m j : K) (i : Fin 2) :
    (affine_substitution_1 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have h := homogeneous_affine_substitution m j (MvPolynomial.isHomogeneous_X K i)
  exact h

theorem total_degree_affine_substitution_le (m j : K) (p : OrthogonalTripotentDecomposition K) :
    (affine_substitution_1 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
  have hX : ∀ i : Fin 2, (affine_substitution_1 m j (MvPolynomial.X i)).totalDegree ≤ 1 := fun i =>
    (affine_substitution_variable_homogeneous m j i).totalDegree_le
  have hmono : affine_substitution_1 m j (MvPolynomial.monomial e (p.coeff e)) =
      MvPolynomial.C (p.coeff e) * (affine_substitution_1 m j (MvPolynomial.X 0) ^ e 0 *
        affine_substitution_1 m j (MvPolynomial.X 1) ^ e 1) := by
    rw [MvPolynomial.monomial_eq, map_mul, affine_substitution_const, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two, map_mul, map_pow, map_pow]
  rw [hmono]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)).trans ?_
  have hle := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  calc e 0 * (affine_substitution_1 m j (MvPolynomial.X 0)).totalDegree + e 1 * (affine_substitution_1 m j (MvPolynomial.X 1)).totalDegree
      ≤ e 0 * 1 + e 1 * 1 := add_le_add (Nat.mul_le_mul_left _ (hX 0)) (Nat.mul_le_mul_left _ (hX 1))
    _ ≤ p.totalDegree := by omega

theorem map_comp_affine_substitution {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) =
      (affine_substitution_1 (φ m) (φ j) : OrthogonalTripotentDecomposition L →+* OrthogonalTripotentDecomposition L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

end Transform

section Model
variable {K : Type} [Field K]

theorem specialization_affine_substitution {G : (OrthogonalTripotentDecomposition K)[X]} (hG : G.Monic) (m j : K) :
    exists_residue_specialization (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K)) (derivative (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K))) =
      affine_substitution_1 m j (exists_residue_specialization G (derivative G)) := by
  rw [derivative_map, exists_residue_specialization, exists_residue_specialization]
  exact (map_norm_adjoin_root_1 (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) hG (derivative G)).symm

theorem tripotent_polynomial_substitution {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} {α β : K} {lam : OrthogonalTripotentDecomposition K} (hD : Data_1 a N G α β lam)
    {m : K} (hm : m ≠ 0) (j : K) :
    Data_1 a N (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * affine_substitution_1 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact homogeneous_affine_substitution m j (hD.form.hom i hi)⟩
  homogeneous_pred := homogeneous_const_mul (homogeneous_affine_substitution m j hD.homogeneous_pred) _
  minimal_relation_of_independent_eval := by
    have hm' : algebraMap K (AlgebraicClosure K) m ≠ 0 := (_root_.map_ne_zero _).2 hm
    rw [Polynomial.map_map, map_comp_affine_substitution, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv (affine_substitution_equiv hm' (algebraMap K (AlgebraicClosure K) j)).toRingEquiv).toMulEquiv).2
      hD.minimal_relation_of_independent_eval
  R := by
    intro h h1 h2
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : OrthogonalTripotentDecomposition K) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hm)).map MvPolynomial.C
    rw [specialization_affine_substitution hD.form.monic] at h1
    rw [specialize_affine_substitution, exists_residue_specialization, dvd_norm_unit_mul_iff hu,
      ← map_norm_adjoin_root_1 (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) hD.form.monic] at h2
    have shifted_commutator_sandwich_eq_zero : (affine_substitution_equiv hm j).symm h ∣ exists_residue_specialization G (derivative G) := by
      have := map_dvd (affine_substitution_equiv hm j).symm h1
      rwa [← auxiliary_subst_eq_affine hm j, AlgEquiv.symm_apply_apply] at this
    have mul_106 : (affine_substitution_equiv hm j).symm h ∣ exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam) := by
      have := map_dvd (affine_substitution_equiv hm j).symm h2
      rwa [RingHom.coe_coe, ← auxiliary_subst_eq_affine hm j, AlgEquiv.symm_apply_apply] at this
    have hlt := hD.R _ shifted_commutator_sandwich_eq_zero mul_106
    have exists_weighted_homogeneous_monic_relation : h.totalDegree ≤ ((affine_substitution_equiv hm j).symm h).totalDegree := by
      have := total_degree_affine_substitution_le m j ((affine_substitution_equiv hm j).symm h)
      rwa [← auxiliary_subst_eq_affine hm j, AlgEquiv.apply_symm_apply] at this
    omega

theorem eval_affine_fractional_substitution {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (m j s t : K) (h_loc_6798 : 1 + j * t ≠ 0) :
    (G.map (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have wed_100 : ![m * (1 - j * (t / (1 + j * t))), m * (t / (1 + j * t))] =
      ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (affine_substitution_1 m j : OrthogonalTripotentDecomposition K →+* OrthogonalTripotentDecomposition K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, eval_affine_substitution, wed_100]
  rw [eval₂_map, hf, eval_weighted_scale hG]

end Model

section DifferentialExactness
variable {R : Type} [CommRing R]

theorem coeff_aeval_one_x (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 1 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 1 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem coeff_eval_first_variable (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 0 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 0 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem support_eq_of_coordinate_eq {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (lie_bracket_eq_zero_of_ne : e' ∈ p.support) (i : Fin 2) (h : e i = e' i) : e = e' := by
  have h1 := hp (MvPolynomial.mem_support_iff.1 he)
  have h2 := hp (MvPolynomial.mem_support_iff.1 lie_bracket_eq_zero_of_ne)
  rw [binary_weight_eq_sum] at h1 h2
  ext l
  fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢ <;> omega

theorem sum_coeff_filter_eq {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) {e : Fin 2 →₀ ℕ}
    (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' => e' i = e i), p.coeff e' = p.coeff e := by
  refine Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun b hb hbe => ?_
  rw [Finset.mem_filter] at hb
  exact absurd (support_eq_of_coordinate_eq hp hb.1 he i hb.2) hbe

theorem homogeneous_specialization_coeff {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e := by
  rw [coeff_aeval_one_x]
  rcases (p.support.filter (fun e => e 1 = k)).eq_empty_or_nonempty with h | ⟨e, he⟩
  · left
    rw [h, Finset.sum_empty]
  · right
    rw [Finset.mem_filter] at he
    refine ⟨e, ?_⟩
    rw [← he.2]
    exact sum_coeff_filter_eq hp he.1 1

theorem coeff_aeval_one_x_1 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  rw [coeff_aeval_one_x, Finset.sum_eq_single (Finsupp.single 1 n)]
  · intro b hb admissible_forms_criterion
    rw [Finset.mem_filter] at hb
    have hw := hp (MvPolynomial.mem_support_iff.1 hb.1)
    rw [binary_weight_eq_sum] at hw
    exact absurd (finsupp_eq_single_of_zero (by omega) hw) admissible_forms_criterion
  · intro h
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h', by simp⟩)

theorem dehomogenize_ne_zero_of_homogeneous_1 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (h0 : p ≠ 0) :
    MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (fun q => q.coeff (e 0)) hq
  simp only [coeff_zero] at h
  rw [coeff_eval_first_variable, sum_coeff_filter_eq hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem nat_degree_dehomogenize_le_of_homogeneous {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_eval_first_variable]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.mem_filter] at he
  have hw := hp (MvPolynomial.mem_support_iff.1 he.1)
  rw [binary_weight_eq_sum] at hw
  omega

end DifferentialExactness

section Discriminant
variable {K : Type} [Field K]

omit [Field K] in
theorem homogeneous_pderiv {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have h2 := hp (left_ne_zero_of_mul he)
  rw [binary_weight_eq_sum] at h2 ⊢
  fin_cases i <;> simp at h2 <;> omega

omit [Field K] in
theorem coeff_derivative_cast {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  simp

omit [Field K] in
theorem derivative_coeff_homogeneous {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicPolynomial a N G) (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative_cast]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

omit [Field K] in
theorem derivative_coeff_eq_zero_of_le {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : WeightedMonicPolynomial a N G) (i : ℕ) (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative_cast, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

theorem CommonFormallyEtaleHypersurfaceChart.weighted_monic_of_singular_chart_1 {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) : WeightedMonicPolynomial a N G := ⟨hG.monic, hG.deg, hG.hom⟩

theorem coeff_directional_derivative (G : (OrthogonalTripotentDecomposition K)[X]) (α β : K) (lam : OrthogonalTripotentDecomposition K) (i : ℕ) :
    (specialize_bivariate_coeffs_2 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (derivative G).coeff i := by
  simp only [specialize_bivariate_coeffs_2, coeff_add, coeff_C_mul, coeff_pderiv_1]

theorem specialized_coeff_zero_of_degree_lt {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) (α β : K) (lam : OrthogonalTripotentDecomposition K) (i : ℕ)
    (hi : N ≤ i) : (specialize_bivariate_coeffs_2 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]⟩
    · exact ⟨1, by rw [← h, ← hG.deg, coeff_natDegree, hG.monic.leadingCoeff, map_one]⟩
  rw [coeff_directional_derivative, hc, derivative_coeff_eq_zero_of_le (CommonFormallyEtaleHypersurfaceChart.weighted_monic_of_singular_chart_1 hG) i hi]
  simp

theorem specialized_coeff_homogeneous {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} {α β : K} {lam : OrthogonalTripotentDecomposition K} (hD : Data_1 a N G α β lam)
    (i : ℕ) : ((specialize_bivariate_coeffs_2 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have ha := hD.a1
    have hc := hD.form.hom i hi.le
    have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - 1) = a * N - a := Nat.mul_sub_one a N
    have h3 : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a hi
    have h1 := homogeneous_pderiv hc 0
    have h2 := homogeneous_pderiv hc 1
    have exists_weighted_homogeneous_monic_relation : a * (N - i) - 1 = a * N - 1 - a * i := by omega
    rw [exists_weighted_homogeneous_monic_relation] at h1 h2
    have h4 := hD.homogeneous_pred.mul (derivative_coeff_homogeneous (CommonFormallyEtaleHypersurfaceChart.weighted_monic_of_singular_chart_1 hD.form) i)
    have h_le_2070 : a - 1 + (a * (N - 1) - a * i) = a * N - 1 - a * i := by omega
    rw [h_le_2070] at h4
    rw [coeff_directional_derivative]
    exact ((homogeneous_const_mul h1 α).add (homogeneous_const_mul h2 β)).add h4
  · rw [specialized_coeff_zero_of_degree_lt hD.form α β lam i (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem resultant_derivative_homogeneous {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} (hG : CommonFormallyEtaleHypersurfaceChart a N G) :
    (exists_residue_specialization G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  residue_specialization_homogeneous hG (derivative_coeff_homogeneous (CommonFormallyEtaleHypersurfaceChart.weighted_monic_of_singular_chart_1 hG)) (fun i hi => derivative_coeff_eq_zero_of_le (CommonFormallyEtaleHypersurfaceChart.weighted_monic_of_singular_chart_1 hG) i
    (by
      by_contra h'
      push_neg at h'
      have : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a (by omega)
      omega))

theorem derivative_resultant_ne_zero_of_irreducible {a N : ℕ} {G : (OrthogonalTripotentDecomposition K)[X]} {α β : K} {lam : OrthogonalTripotentDecomposition K} (hD : Data_1 a N G α β lam) :
    exists_residue_specialization G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hP : 0 < a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : a * N * (N - 1) = a * N * N - a * N := Nat.mul_sub_one _ _
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  have spe_100 : N * (a * N) = a * N * N := mul_comm _ _
  have finite_prime_condition_of_max_valuation_diff : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N hP
  by_cases h_loc_3015 : exists_residue_specialization G (specialize_bivariate_coeffs_2 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [h_loc_3015]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow] at h
    omega
  · have hΦ := residue_specialization_homogeneous hD.form (w := a * N - 1) (specialized_coeff_homogeneous hD)
      (fun i hi => specialized_coeff_zero_of_degree_lt hD.form α β lam i (by
        by_contra h'
        push_neg at h'
        have : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a h'
        omega))
    have h := hD.R _ (by rw [h0]; exact dvd_zero _) (dvd_refl _)
    rw [hΦ.totalDegree h_loc_3015] at h
    omega

end Discriminant

section Transfer

theorem homogeneous_of_map_homogeneous {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (h : (MvPolynomial.map f p).IsHomogeneous n) : p.IsHomogeneous n := by
  intro e he
  apply h
  rw [MvPolynomial.coeff_map]
  exact (map_ne_zero_iff f hf).2 he

theorem weighted_monic_of_map {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {f : R →+* S}
    (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : WeightedMonicPolynomial a N (G.map (MvPolynomial.map f))) : WeightedMonicPolynomial a N G where
  monic := by
    have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
    have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  deg := by rw [← natDegree_map_eq_of_injective (MvPolynomial.map_injective (σ := Fin 2) f hf), h.deg]
  hom i hi := homogeneous_of_map_homogeneous hf (by rw [← coeff_map]; exact h.hom i hi)

theorem eval_dehomogenize_1 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, eval_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

theorem aeval_bivariate_specialization {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : MvPolynomial (Fin 2) R)
    (x : S) : Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

end Transfer

end w_arith.D.CharacteristicPhaseAction
