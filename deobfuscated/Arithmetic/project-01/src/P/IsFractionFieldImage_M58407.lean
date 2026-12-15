module
public import P.PrimeLocalProjector_M02036
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
open Dual
open scoped NNReal

variable {Φ : Type} [Field Φ]

variable (Φ) in
private abbrev IsFractionFieldImage : Type := FractionRing (MvPolynomial (Fin 1) Φ)

variable (Φ) in
private def fraction_field_image : IsFractionFieldImage Φ := algebraMap (MvPolynomial (Fin 1) Φ) (IsFractionFieldImage Φ) (MvPolynomial.X 0)

private theorem polynomial_fraction_field_map (P : MvPolynomial (Fin 1) Φ) :
    MvPolynomial.aeval ![fraction_field_image Φ] P = algebraMap (MvPolynomial (Fin 1) Φ) (IsFractionFieldImage Φ) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply Φ (MvPolynomial (Fin 1) Φ) (IsFractionFieldImage Φ),
      MvPolynomial.algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p i hp =>
    obtain rfl := Subsingleton.elim i 0
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X]
    rfl

private theorem singleton_algebraic_independent : AlgebraicIndependent Φ ![fraction_field_image Φ] := by
  have h : ![fraction_field_image Φ] = IsScalarTower.toAlgHom Φ (MvPolynomial (Fin 1) Φ) (IsFractionFieldImage Φ) ∘ MvPolynomial.X := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    rfl
  rw [h]
  exact (MvPolynomial.algebraicIndependent_X (Fin 1) Φ).map' (IsFractionRing.injective _ _)

private theorem adjoin_singleton_eq_top_1 : IntermediateField.adjoin Φ (Set.range ![fraction_field_image Φ]) = ⊤ := by
  have hm : ∀ P : MvPolynomial (Fin 1) Φ,
      MvPolynomial.aeval ![fraction_field_image Φ] P ∈ IntermediateField.adjoin Φ (Set.range ![fraction_field_image Φ]) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact IntermediateField.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) Φ) x
  rw [← polynomial_fraction_field_map, ← polynomial_fraction_field_map]
  exact div_mem (hm a) (hm b)

private theorem constant_mem_and_eval (w : Valuation Φ ℝ≥0) (v : Valuation (IsFractionFieldImage Φ) ℝ≥0) (wed_100 : Dual.IntegralValuationPresentation w v ![fraction_field_image Φ])
    (a : Φ) : v (algebraMap Φ (IsFractionFieldImage Φ) a) = w a := by
  classical
  have h := wed_100 (MvPolynomial.C a)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases ha : a = 0 <;> simp [ha, MvPolynomial.support_C]

private theorem polynomial_valuation_in_range (s : AbsoluteValueExtensionPoint) (w : Valuation Φ ℝ≥0) (hw : ∀ x, ∃ c, w x = s.v c)
    (v : Valuation (IsFractionFieldImage Φ) ℝ≥0) (wed_100 : Dual.IntegralValuationPresentation w v ![fraction_field_image Φ]) (P : MvPolynomial (Fin 1) Φ) :
    ∃ c, v (algebraMap _ (IsFractionFieldImage Φ) P) = s.v c := by
  rw [← polynomial_fraction_field_map, wed_100 P]
  rcases P.support.eq_empty_or_nonempty with he | eva_108
  · exact ⟨0, by simp [he]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ eva_108 fun d => w (P.coeff d)
    obtain ⟨c, hc⟩ := hw (P.coeff d)
    exact ⟨c, hd.trans hc⟩

private theorem exists_base_element_of_same_valuation (s : AbsoluteValueExtensionPoint) (w : Valuation Φ ℝ≥0) (hw : ∀ x, ∃ c, w x = s.v c)
    (v : Valuation (IsFractionFieldImage Φ) ℝ≥0) (wed_100 : Dual.IntegralValuationPresentation w v ![fraction_field_image Φ]) (y : IsFractionFieldImage Φ) : ∃ c, v y = s.v c := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) Φ) y
  obtain ⟨c₁, h₁⟩ := polynomial_valuation_in_range s w hw v wed_100 a
  obtain ⟨c₂, h₂⟩ := polynomial_valuation_in_range s w hw v wed_100 b
  exact ⟨c₁ / c₂, by rw [map_div₀, map_div₀, h₁, h₂]⟩

private theorem maximum_attained_twice {Ω ι : Type} [Field Ω] (w : Valuation Ω ℝ≥0) (s : Finset ι) (y : ι → Ω)
    (hs : ∑ i ∈ s, y i = 0) (eva_108 : ∃ i ∈ s, y i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ y i ≠ 0 ∧ w (y i) = w (y j) := by
  classical
  obtain ⟨k, hk, hyk⟩ := eva_108
  obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun i => w (y i)) ⟨k, hk⟩
  have hyi : y i ≠ 0 := by
    intro h0
    have h1 := hmax k hk
    rw [h0, map_zero] at h1
    exact hyk ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  have h_loc_18471 : w (y i) ≠ 0 := (Valuation.ne_zero_iff w).2 hyi
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ j ∈ s.erase i, w (y j) < w (y i) := fun j hj =>
    lt_of_le_of_ne (hmax j (Finset.mem_of_mem_erase hj))
      (fun h => hcon i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm hyi h.symm)
  have hsum := w.map_sum_lt h_loc_18471 hlt
  rw [← Finset.add_sum_erase s y hi, add_eq_zero_iff_eq_neg] at hs
  have h2 := congrArg w hs
  rw [Valuation.map_neg] at h2
  rw [← h2] at hsum
  exact lt_irrefl _ hsum

private theorem root_in_valuation_range (s : AbsoluteValueExtensionPoint) {A B r : ℝ≥0} {i j : ℕ} (hij : i < j) (hB : B ≠ 0) (hr : r ≠ 0)
    (h : A * r ^ i = B * r ^ j) (hA' : ∃ c, A = s.v c) (hB' : ∃ c, B = s.v c) : ∃ c, r = s.v c := by
  obtain ⟨a, rfl⟩ := hA'
  obtain ⟨b, rfl⟩ := hB'
  have hn : 0 < j - i := Nat.sub_pos_of_lt hij
  have hj : r ^ j = r ^ (j - i) * r ^ i := by rw [← pow_add, Nat.sub_add_cancel hij.le]
  have ten_101 : r ^ (j - i) = s.v (a / b) := by
    rw [map_div₀, eq_div_iff hB]
    apply mul_right_cancel₀ (pow_ne_zero i hr)
    rw [h, hj]
    ring
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  refine ⟨z, (pow_left_inj₀ zero_le zero_le hn.ne').1 ?_⟩
  rw [ten_101, ← hz, map_pow]

private theorem exists_valuation_representative {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (s : AbsoluteValueExtensionPoint) (v : Valuation K ℝ≥0) (wed_100 : ∀ y, ∃ c, v y = s.v c) (w₀ : Valuation Ω ℝ≥0)
    (hw₀ : ∀ y, w₀ (algebraMap K Ω y) = v y) (x : Ω) : ∃ c, w₀ x = s.v c := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  obtain ⟨p, hp, hpx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  rw [Polynomial.aeval_eq_sum_range] at hpx
  obtain ⟨i, -, j, -, hij, hyi, heq⟩ := maximum_attained_twice w₀ _ _ hpx
    ⟨p.natDegree, Finset.self_mem_range_succ _, by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (Polynomial.leadingCoeff_ne_zero.2 hp)) (pow_ne_zero _ hx)⟩
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, hw₀, hw₀] at heq
  have hr : w₀ x ≠ 0 := (Valuation.ne_zero_iff w₀).2 hx
  have hA : v (p.coeff i) ≠ 0 :=
    (Valuation.ne_zero_iff v).2 fun h => hyi (by rw [h, zero_smul])
  have hB : v (p.coeff j) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at heq
    exact mul_ne_zero hA (pow_ne_zero _ hr) heq
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact root_in_valuation_range s hlt hB hr heq (wed_100 _) (wed_100 _)
  · exact root_in_valuation_range s hlt hA hr heq.symm (wed_100 _) (wed_100 _)

private theorem is_alg_closed_residue_field_of_valuation {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w₀ : Valuation Ω ℝ≥0) :
    IsAlgClosed (IsLocalRing.ResidueField w₀.valuationSubring) := by
  refine IsAlgClosed.of_exists_root _ fun p hp hirr => ?_
  obtain ⟨q, h_loc_3965, -, h_monic_21⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective (f := IsLocalRing.residue w₀.valuationSubring)
      IsLocalRing.residue_surjective p)) hp
  have exists_weighted_homogeneous_monic_relation : (q.map (algebraMap w₀.valuationSubring Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ (by rw [h_monic_21.leadingCoeff, map_one]; exact one_ne_zero)]
    intro h0
    have h1 := Polynomial.degree_pos_of_irreducible hirr
    rw [← h_loc_3965, Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _
      (by rw [h_monic_21.leadingCoeff, map_one]; exact one_ne_zero), h0] at h1
    exact lt_irrefl _ h1
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ exists_weighted_homogeneous_monic_relation
  have hint : IsIntegral w₀.valuationSubring z := ⟨q, h_monic_21, by rw [← Polynomial.eval_map]; exact hz⟩
  have coordinate_height_bound_one : w₀ z ≤ 1 := (Valuation.valuationSubring.integers (v := w₀)).isIntegral_iff_v_le_one.1 hint
  set z' : w₀.valuationSubring := ⟨z, (w₀.mem_valuationSubring_iff z).2 coordinate_height_bound_one⟩
  have h0 : q.eval z' = 0 := by
    apply Subtype.ext
    change algebraMap w₀.valuationSubring Ω (q.eval z') = 0
    rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
    exact hz
  refine ⟨IsLocalRing.residue w₀.valuationSubring z', ?_⟩
  rw [← h_loc_3965, Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]

theorem valuation_extension_criterion_5 : valuation_comparison_condition_4 := by
  intro h_loc_15241 hGE Φ _ _ s w hw
  obtain ⟨v, wed_100⟩ := hGE Φ (IsFractionFieldImage Φ) 1 ![fraction_field_image Φ] w singleton_algebraic_independent adjoin_singleton_eq_top_1
  obtain ⟨w₀, hw₀⟩ := h_loc_15241 (IsFractionFieldImage Φ) (AlgebraicClosure (IsFractionFieldImage Φ)) v
  let ι : Φ →+* AlgebraicClosure (IsFractionFieldImage Φ) :=
    (algebraMap (IsFractionFieldImage Φ) (AlgebraicClosure (IsFractionFieldImage Φ))).comp (algebraMap Φ (IsFractionFieldImage Φ))
  letI : Algebra base_field (AlgebraicClosure (IsFractionFieldImage Φ)) := (ι.comp (algebraMap base_field Φ)).toAlgebra
  let l : Φ →ₐ[base_field] AlgebraicClosure (IsFractionFieldImage Φ) := { ι with commutes' := fun _ => rfl }
  have h_loc_6334 : map_of_equiv_add_smul w₀ l = w :=
    Valuation.ext fun a => (hw₀ (algebraMap Φ (IsFractionFieldImage Φ) a)).trans (constant_mem_and_eval w v wed_100 a)
  refine ⟨AlgebraicClosure (IsFractionFieldImage Φ), inferInstance, inferInstance, inferInstance, w₀, l,
    algebraMap (IsFractionFieldImage Φ) (AlgebraicClosure (IsFractionFieldImage Φ)) (fraction_field_image Φ), ⟨fun c => ?_, fun x => ?_⟩, h_loc_6334,
    is_alg_closed_residue_field_of_valuation w₀, ?_⟩
  · change w₀ (algebraMap (IsFractionFieldImage Φ) _ (algebraMap Φ (IsFractionFieldImage Φ) (algebraMap base_field Φ c))) = s.v c
    rw [hw₀, constant_mem_and_eval w v wed_100, hw.1]
  · exact exists_valuation_representative s v (exists_base_element_of_same_valuation s w hw.2 v wed_100) w₀ hw₀ x
  · intro P
    have hg : (algebraMap (IsFractionFieldImage Φ) (AlgebraicClosure (IsFractionFieldImage Φ)) ∘ ![fraction_field_image Φ]) =
        ![algebraMap (IsFractionFieldImage Φ) (AlgebraicClosure (IsFractionFieldImage Φ)) (fraction_field_image Φ)] := by
      funext i
      obtain rfl := Subsingleton.elim i 0
      rfl
    change w₀ (MvPolynomial.eval₂ ι ![algebraMap (IsFractionFieldImage Φ) (AlgebraicClosure (IsFractionFieldImage Φ)) (fraction_field_image Φ)] P) = _
    rw [← hg, ← MvPolynomial.eval₂_comp_left, ← MvPolynomial.aeval_def, hw₀, wed_100 P, h_loc_6334]

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.SemilinearNormComparison
