module
public import P.SquareCornerBounds_M67794
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.MatrixFactorZero_M50049
public import P.ExistsThetaDifferenceMatrix_M70813
public import P.HomogeneousSpanEqCoreRelation_M00286
public import P.FinsetSumMemCone_M24116
public import P.ConeOfNonnegativeFamily_M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2.ArithmeticMatrixBounds_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

theorem series_lift_comp_add {R : Type} [CommRing R] {r : ℕ} (a b : R) (v : Fin (r + 1) → R) :
    PrimeMeasureTheory.exists_unique_power_series_lift a (fun i => PrimeMeasureTheory.exists_unique_power_series_lift b v i) = PrimeMeasureTheory.exists_unique_power_series_lift (a + b) v := by
  show (PrimeMeasureTheory.scalar_step_matrix r a).mulVec ((PrimeMeasureTheory.scalar_step_matrix r b).mulVec v) = (PrimeMeasureTheory.scalar_step_matrix r (a + b)).mulVec v
  rw [Matrix.mulVec_mulVec, PrimeMeasureTheory.matrix_family_mul]

theorem power_series_lift_zero {R : Type} [CommRing R] {r : ℕ} (v : Fin (r + 1) → R) : PrimeMeasureTheory.exists_unique_power_series_lift 0 v = v := by
  rw [PrimeMeasureTheory.exists_unique_power_series_lift, PrimeMeasureTheory.matrix_factor_zero, Matrix.one_mulVec]

theorem lower_triangular_mul_vec_add {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hM : ∀ i j, i < j → M i j = 0) (F c : Fin (r + 1) → R) (i : Fin (r + 1)) :
    M.mulVec (F + c) i = M i i * F i + ((∑ j, if j < i then M i j * F j else 0) + ∑ j, M i j * c j) := by
  have key : ∀ j, M i j * F j = (if j < i then M i j * F j else 0) + if i = j then M i j * F j else 0 := by
    intro j
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne']
    · simp
    · simp [hM i j h, not_lt.mpr h.le, h.ne]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

def rotate_product_equiv (r : ℕ) (ν Λ : Type) : (Fin (r + 1) × ν) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun b := ((b.2, b.1.1), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def swap_finite_index_equiv (r : ℕ) (ν Λ : Type) : (ν × Fin (r + 1)) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun y := ((y.1.1, y.2), y.1.2)
  invFun b := ((b.1.1, b.2), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem block_matrix_reindex {R : Type} [CommRing R] [Fintype R] {r : ℕ} {σ σ' B : Type} [Fintype σ] [Fintype σ']
    [DecidableEq σ] [DecidableEq σ'] (e : σ ≃ B × Fin (r + 1)) (e' : σ' ≃ B × Fin (r + 1))
    (N : B → Matrix (Fin (r + 1)) (Fin (r + 1)) R) (hN : ∀ b, IsUnit (N b).det) {G : characteristic_locus → σ → R}
    (hG : siegel_uniformization_1 G) :
    siegel_uniformization_1 fun ω (y : σ') => (N (e' y).1).mulVec (fun i => G ω (e.symm ((e' y).1, i))) (e' y).2 := by
  let f : (σ → R) →+ (σ' → R) :=
    { toFun := fun g y => (N (e' y).1).mulVec (fun i => g (e.symm ((e' y).1, i))) (e' y).2
      map_zero' := by
        funext y
        change (N (e' y).1).mulVec (0 : Fin (r + 1) → R) (e' y).2 = 0
        rw [Matrix.mulVec_zero]
        rfl
      map_add' := fun g g' => by
        funext y
        change (N (e' y).1).mulVec ((fun i => g (e.symm ((e' y).1, i))) + fun i => g' (e.symm ((e' y).1, i)))
          (e' y).2 = _
        rw [Matrix.mulVec_add]
        rfl }
  have hf : Function.Surjective f := fun g => by
    refine ⟨fun x => ((N (e x).1)⁻¹.mulVec fun i => g (e'.symm ((e x).1, i))) (e x).2, ?_⟩
    funext y
    change (N (e' y).1).mulVec (fun i => ((N (e (e.symm ((e' y).1, i))).1)⁻¹.mulVec
      fun k => g (e'.symm ((e (e.symm ((e' y).1, i))).1, k))) (e (e.symm ((e' y).1, i))).2) (e' y).2 = g y
    simp only [Equiv.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hN _), Matrix.one_mulVec]
    simp
  exact hG.comp (prime_condition_of_surjective f hf)

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem exists_theta_unit_matrix (S : DerivationEmbeddingInvariance D) {n r : ℕ} {a : PrimeMeasureTheory.SignOrderData r} (ha : PrimeMeasureTheory.sign_order_condition_1 n a) (hf : PrimeMeasureTheory.denominator_growth_condition p a)
    (t : ZMod (p ^ n)) (ht : IsUnit t) {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 Z) :
    ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → M i j = 0) ∧
      (∀ i, IsUnit (M i i)) ∧
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => PrimeMeasureTheory.exists_unique_power_series_lift t (Z ω)) =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) fun ω => M.mulVec (Z ω) := by
  obtain ⟨T, adj_101, pol_110, hT⟩ := exists_theta_difference_matrix S ha hf (s := ((t.val : ℕ) : ℤ)) (s' := 0) (by simpa using ht) int_109
  refine ⟨T, adj_101, pol_110, ?_⟩
  simp only [PrimeMeasureTheory.theta_signed_value, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, power_series_lift_zero] at hT
  exact hT

theorem prime_power_profile_bound (S : DerivationEmbeddingInvariance D) {n r : ℕ} {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]
    (e : σ ≃ B × Fin (r + 1)) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ x, com_125.nonnegative_function_family_bound n (a x))
    {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n a E = prime_power_fiber_scaling_finset_sum Finset.univ fun b =>
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n (fun i => a (e.symm (b, i))) fun ω i => E ω (e.symm (b, i)) := by
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := S.exists_additive_pairing_cone_2 (n := n) (E := fun x ω => E ω x) hE
  unfold com_125.Cone.homogeneous_mem_span_of_degree_gt
  rw [← Finset.map_univ_equiv e.symm, PrimeAverages.sum_character_map hfl, ← Finset.univ_product_univ,
    com_125.Cone.LocalResidueMeasures.sum_character_product hfl]
  all_goals first
    | rfl
    | (intro q; exact hmem _ _ (com_125.Cone.cone_of_nonnegative_family _ (ha _)))
    | (intro q _; exact hmem _ _ (com_125.Cone.cone_of_nonnegative_family _ (ha _)))

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2.ArithmeticMatrixBounds_1

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ArithmeticMatrixBounds_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem prime_sign_family_bound (w : FlatUltrafilterModel L) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {ν Θ : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] (A : ν → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ κ, PrimeMeasureTheory.sign_order_condition_1 n (A κ))
    (h_loc_19363 : ∀ κ, PrimeMeasureTheory.denominator_growth_condition (P : ℕ) (A κ)) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (τ : L ≃ₐ[ℚ] L)
    (hs : ∀ τ', τ' ≠ τ → IsUnit (s τ - s τ'))
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P : ℕ) ^ n)) (T : characteristic_locus → Θ)
    (ψ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (h_le_5388 : siegel_uniformization_1 (exi_114 (fun o i => F i o) T)) :
    ∃ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      galois_residue_profile w P n A (fun _ => s τ)
          (fun y o => PrimeMeasureTheory.exists_unique_power_series_lift (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        w.exists_derivation_over_algebraic_extension.homogeneous_mem_span_of_degree_gt P n (fun x => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
          (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F x o + φ x (T o) fun j => F j o) := by
  classical
  haveI := (w.exists_derivation_over_algebraic_extension.core P).dense
  obtain ⟨G, h_loc_7129⟩ : ∃ G : characteristic_locus → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      G = fun o j => F j o + ψ j (T o) := ⟨_, rfl⟩
  have hG : siegel_uniformization_1 G := by
    obtain ⟨hF, -, h_loc_10636⟩ := uniform_pair_iff.mp h_le_5388
    have h := (Indep.finite_polynomial_system_estimate hF h_loc_10636 fun t => Equiv.addRight fun j => ψ j t).1
    have e : (fun ω => (Equiv.addRight fun j => ψ j (T ω)) fun i => F i ω) = G := by
      funext ω j
      simp [h_loc_7129]
    exact (congrArg siegel_uniformization_1 e).mp h
  have h_loc_11788 : ∀ b : ν × (L ≃ₐ[ℚ] L), ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)),
      (∀ i j, i < j → M i j = 0) ∧ (∀ i, IsUnit (M i i)) ∧
      com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n (A b.1) (fun ω => PrimeMeasureTheory.exists_unique_power_series_lift (s τ - s b.2) fun i => G ω ((i, b.1), b.2)) =
        com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n (fun i => A b.1 (if b.2 = τ then i else Fin.rev i))
          fun ω => M.mulVec fun i => G ω ((i, b.1), b.2) := by
    intro b
    have int_109 : siegel_uniformization_1 fun ω (i : Fin (r + 1)) => G ω ((i, b.1), b.2) := by
      let f : ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →+ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
        { toFun := fun g i => g ((i, b.1), b.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun g => ⟨fun j => g j.1.1, rfl⟩
      exact hG.comp (prime_condition_of_surjective f hf)
    by_cases hb : b.2 = τ
    · refine ⟨1, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp, ?_⟩
      simp only [hb, sub_self, ↓reduceIte, power_series_lift_zero, Matrix.one_mulVec]
    · obtain ⟨M, h0, h1, hM⟩ := exists_theta_unit_matrix (w.exists_derivation_over_algebraic_extension.sys P h7) (hA b.1) (h_loc_19363 b.1) (s τ - s b.2) (hs b.2 hb) int_109
      refine ⟨M, h0, h1, ?_⟩
      simpa only [hb, ↓reduceIte, Function.comp_def] using hM
  choose M first_period_eq hM1 h_loc_19620 using h_loc_11788
  have h_loc_14830 : ∀ b, IsUnit (M b).det := fun b => by
    rw [Matrix.det_of_isLowerTriangular _ fun ⦃i j⦄ hij => first_period_eq b i j hij]
    exact IsUnit.prod_univ_iff.mpr (hM1 b)
  have height_bihomogeneous_le : ∀ ω (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)),
      (M (rotate_product_equiv r ν _ x).1).mulVec (fun i => G ω ((rotate_product_equiv r ν _).symm ((rotate_product_equiv r ν _ x).1, i)))
          (rotate_product_equiv r ν _ x).2 =
        ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x ω +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) ω else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T ω)) := by
    rintro ω ⟨⟨i, κ⟩, τ'⟩
    have h_loc_1919 : (fun i' => G ω ((i', κ), τ')) = (fun i' => F ((i', κ), τ') ω) + fun i' => ψ ((i', κ), τ') (T ω) := by
      funext i'
      simp [h_loc_7129]
    show (M (κ, τ')).mulVec (fun i' => G ω ((i', κ), τ')) i =
      ((hM1 (κ, τ') i).unit : ZMod ((P : ℕ) ^ n)) * F ((i, κ), τ') ω +
        ((∑ j, if j < i then M (κ, τ') i j * F ((j, κ), τ') ω else 0) + ∑ j, M (κ, τ') i j * ψ ((j, κ), τ') (T ω))
    rw [h_loc_1919, lower_triangular_mul_vec_add _ (first_period_eq _), IsUnit.unit_spec]
  have hV : siegel_uniformization_1 fun o (y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      PrimeMeasureTheory.exists_unique_power_series_lift (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2 :=
    block_matrix_reindex (rotate_product_equiv r ν _) (swap_finite_index_equiv r ν _) (fun b => PrimeMeasureTheory.scalar_step_matrix r (s τ - s b.2))
      (fun b => Matrix.isUnit_det_of_right_inverse (B := PrimeMeasureTheory.scalar_step_matrix r (-(s τ - s b.2)))
        (by rw [PrimeMeasureTheory.matrix_family_mul, add_neg_cancel, PrimeMeasureTheory.matrix_factor_zero])) hG
  have hW : siegel_uniformization_1 fun o (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) =>
      ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
        ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
          ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o)) :=
    (congrArg siegel_uniformization_1 (funext fun o => funext fun x => height_bihomogeneous_le o x)).mp
      (block_matrix_reindex (rotate_product_equiv r ν _) (rotate_product_equiv r ν _) M h_loc_14830 hG)
  have key : com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
        (fun o y => PrimeMeasureTheory.exists_unique_power_series_lift (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n
        (fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
        (fun o x => ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o))) := by
    rw [prime_power_profile_bound (a := fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2) _ (swap_finite_index_equiv r ν _)
        (fun y => hA y.1.1 y.1.2) hV,
      prime_power_profile_bound (a := fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) =>
        A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1)) _ (rotate_product_equiv r ν _) (fun x => hA _ _) hW]
    congr 1
    funext ⟨κ, τ'⟩
    refine (h_loc_19620 (κ, τ')).trans
      (congrArg (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n _) (funext fun ω => funext fun i => ?_))
    exact height_bihomogeneous_le ω ((i, κ), τ')
  refine ⟨fun x => (hM1 (x.1.2, x.2) x.1.1).unit, fun x t Y =>
    (∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * Y ((j, x.1.2), x.2) else 0) +
      ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) t, ?_, ?_⟩
  · intro x t Y Y' hY
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with hj
    · rw [hY ((j, x.1.2), x.2) hj]
    · rfl
  · have e1 : galois_residue_profile w P n A (fun _ => s τ)
        (fun y o => PrimeMeasureTheory.exists_unique_power_series_lift (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        (w.exists_derivation_over_algebraic_extension.core P).exi_102 (com_125.Cone.homogeneous_mem_span_of_degree_gt (w.exists_derivation_over_algebraic_extension.sys P h7) n
          (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
          fun o y => PrimeMeasureTheory.exists_unique_power_series_lift (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) := by
      unfold galois_residue_profile
      rw [com_125.FlatUltrafilterModel.homogeneous_span_eq_core_relation w.exists_derivation_over_algebraic_extension P h7]
      congr 2
      funext o y
      rw [h_loc_7129, sub_eq_add_neg, ← series_lift_comp_add]
    rw [e1, com_125.FlatUltrafilterModel.homogeneous_span_eq_core_relation w.exists_derivation_over_algebraic_extension P h7]
    exact congrArg _ key

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticDistribution_2
