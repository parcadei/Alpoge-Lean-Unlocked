import P.ExplicitInequalities_M86570
import P.AnalyticAtMatrixOf_M60607
import P.ExistsChartForParameterFiber_M57298

namespace NumberFieldEmbeddings_1.exponential_integrability_flag_lifting

open ComplexArithmetic.K is_dependent_over_set Matrix Eff_100 NumberField Height CategoryTheory AlgebraicGeometry ComplexTorusAction

namespace valuation_lift_with_prescribed_residue

variable {K : Equ_100} {A : Abe_100 K} {m : ℕ}

def exists_geometric_bound_of_generators (c : AffineRatioCover A.X (Fin m)) : SmoothCoordinateFrame A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem derivation_compatibility_map (c : AffineRatioCover A.X (Fin m)) {R : Type} [CommRing R] (ψ : K →+* R)
    {P : WittCoordinateLift A (RingHom.id K)} {y : Fin m → K} (h : c.represents_in_ratio_cover P.derivation_compatibility_of_realizations y) :
    c.represents_in_ratio_cover (WittCoordinateLift.map A ψ (RingHom.comp_id ψ) P).derivation_compatibility_of_realizations fun i => ψ (y i) :=
  SmoothCoordinateFrame.EtaleSolution.map (exists_geometric_bound_of_generators c) ψ h

theorem ratio_coordinates_ne_zero (c : AffineRatioCover A.X (Fin m)) {R : Type} [CommRing R] [Nontrivial R]
    {P : Spec (.of R) ⟶ A.X.left} {y : Fin m → R} (h : c.represents_in_ratio_cover P y) : y ≠ 0 := fun z => by
  obtain ⟨j, -, u, -⟩ := h
  exact u.ne_zero (congrFun z j)

theorem map_injective_1 (c : AffineRatioCover A.X (Fin m)) {R : Type} [Field R] (ψ : K →+* R) :
    Function.Injective (WittCoordinateLift.map A ψ (RingHom.comp_id ψ)) := fun P Q h => by
  let c' := exists_geometric_bound_of_generators c
  obtain ⟨x, hx⟩ := c'.exists_etale_solution P.derivation_compatibility_of_realizations
  obtain ⟨y, hy⟩ := c'.exists_etale_solution Q.derivation_compatibility_of_realizations
  have e : specMap_1 ψ ≫ P.derivation_compatibility_of_realizations = specMap_1 ψ ≫ Q.derivation_compatibility_of_realizations := congrArg WittCoordinateLift.derivation_compatibility_of_realizations h
  have hy' := SmoothCoordinateFrame.EtaleSolution.map c' ψ hy
  rw [← e] at hy'
  obtain ⟨a, ha⟩ := (SmoothCoordinateFrame.EtaleSolution.smul c' (SmoothCoordinateFrame.EtaleSolution.map c' ψ hx)).1 hy'
  obtain ⟨j, -, xj, -⟩ := id hx
  have hψ : ψ (x j) ≠ 0 := (xj.map ψ).ne_zero
  have hj : ψ (y j) = a * ψ (x j) := by simpa [Units.smul_def] using congrFun ha j
  have hb : ∀ i, y i = y j / x j * x i := fun i => ψ.injective (by
    have hi : ψ (y i) = a * ψ (x i) := by simpa [Units.smul_def] using congrFun ha i
    rw [map_mul, map_div₀, hi, hj, mul_div_cancel_right₀ _ hψ])
  have hb₀ : y j / x j ≠ 0 := fun z => ratio_coordinates_ne_zero c hy (funext fun i => by
    rw [hb i, z, zero_mul, Pi.zero_apply])
  have hP : c'.EtaleSolution P.derivation_compatibility_of_realizations y := (SmoothCoordinateFrame.EtaleSolution.smul c' hx).2 ⟨Units.mk0 _ hb₀, funext fun i => by
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, ← hb i]⟩
  exact WittCoordinateLift.ext (congrArg (fun f => f.left) (SmoothCoordinateFrame.EtaleSolution.ext c' (P := P.hom) (Q := Q.hom) hP hy))

end valuation_lift_with_prescribed_residue

open valuation_lift_with_prescribed_residue in
theorem lift_of_relations : number_field_ideal_factorization_condition → valuation_lift_with_prescribed_residue := by
  intro hS K _ A e m c U t u hu k Z X P hX
  have law := (hS K A e m c U t u hu k Z X hX).2.2
  have h_loc_3464 := hu.surj
  set ι := e.comp (algebraMap K Alg_100)
  let eval_eq_zero_of_aeval_eq_zero_of_indep := WittCoordinateLift.map A ι (RingHom.comp_id ι)
  have h_loc_17054 : ∀ Q, (eval_eq_zero_of_aeval_eq_zero_of_indep Q).derivation_compatibility_of_realizations = specMap_1 ι ≫ Q.derivation_compatibility_of_realizations := fun Q => rfl
  have lie_bracket_intertwining : Function.Surjective Z.cover := fun Q => by
    obtain ⟨v, rfl⟩ := h_loc_3464 Q
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨x, rfl⟩ := R.surjective w
    exact ⟨x, by rw [Z.coordinate_pow_eq_sum, hR]⟩
  obtain ⟨a, ha⟩ := lie_bracket_intertwining (eval_eq_zero_of_aeval_eq_zero_of_indep P)
  have hj : ∀ j : ℤ, Z.cover (j • a) = eval_eq_zero_of_aeval_eq_zero_of_indep (j • P) := fun j => by rw [map_zsmul, map_zsmul, ha]
  have hn : ∀ j : ℤ, Z.cover (-(j • a)) = eval_eq_zero_of_aeval_eq_zero_of_indep (-(j • P)) := fun j => by rw [map_neg, map_neg, hj]
  refine ⟨a, fun σ => (law σ a a).2 ?_, fun j => ⟨?_, ?_, fun y y' hy hy' => ?_⟩⟩
  · have fix : (σ.1 : ℂ →+* ℂ).comp ι = ι := RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
    show (Z.cover a).derivation_compatibility_of_realizations = specMap_1 (σ.1 : ℂ →+* ℂ) ≫ (Z.cover a).derivation_compatibility_of_realizations
    rw [ha, h_loc_17054, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fix]
  · show (Z.cover (j • a)).derivation_compatibility_of_realizations = _
    rw [hj]
    rfl
  · rw [hX.periods, hj]
    exact ⟨fun h => map_injective_1 c ι (h.trans (map_zero eval_eq_zero_of_aeval_eq_zero_of_indep).symm), fun h => by rw [h, map_zero]⟩
  · have k₁ := Z.exists_derivation_test_family (j • a)
    have k₂ := Z.exists_derivation_test_family (-(j • a))
    rw [hj] at k₁
    rw [hn] at k₂
    obtain ⟨v, wed_100⟩ := (SmoothCoordinateFrame.EtaleSolution.smul (exists_geometric_bound_of_generators c) (derivation_compatibility_map c ι hy)).1 k₁
    obtain ⟨v', hv'⟩ := (SmoothCoordinateFrame.EtaleSolution.smul (exists_geometric_bound_of_generators c) (derivation_compatibility_map c ι hy')).1 k₂
    have h₁ : ∀ l, Z.form l (j • a) = v * ι (y l) := fun l => by simpa [Units.smul_def] using congrFun wed_100 l
    have h₂ : ∀ l, Z.form l (-(j • a)) = v' * ι (y' l) := fun l => by simpa [Units.smul_def] using congrFun hv' l
    refine ⟨fun i => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3)),
      ⟨(v : ℂ) ^ 2 * (v' : ℂ) ^ 2, by simp, funext fun i => ?_⟩, ?_⟩
    · simp only [PeriodCoverData.embedding_comparison_of_local_bounds, h₁, h₂, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · have hx : ∀ b : Fin 4, ![y, y', y, y'] b ≠ 0 := fun b => by
        fin_cases b
        exacts [ratio_coordinates_ne_zero c hy, ratio_coordinates_ne_zero c hy',
          ratio_coordinates_ne_zero c hy, ratio_coordinates_ne_zero c hy']
      have key := logHeight_fun_prod_eq (ι := fun _ : Fin 4 => Fin m) hx
      simp only [Fin.prod_univ_four, Fin.sum_univ_four] at key
      have hw : (fun i : Fin 4 → Fin m => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3))) =
          fun I => ![y, y', y, y'] 0 (I 0) * ![y, y', y, y'] 1 (I 1) * ![y, y', y, y'] 2 (I 2) *
            ![y, y', y, y'] 3 (I 3) := funext fun i => by simp only [Matrix.cons_val]; ring
      rw [hw, key]
      simp only [Matrix.cons_val]
      ring

end NumberFieldEmbeddings_1.exponential_integrability_flag_lifting
