import P.FiltrationBreakpoints_M06414
import P.TrdegOfIndependentCoordinatePolynomial_M28292
import P.ValueSmulOfWeightedHomogeneous_M55937

noncomputable section

namespace w_arith.ValuedPolynomialExtensions

open MvPolynomial NumberField Module Height V.SchemeSetting_1 V.EffectiveForm_1 HeightTransfer_1 Hyperbolic_1 Brody_1

namespace number_field_specialization_2

theorem projective_kobayashi_chain_map {N N' : ℕ} (ι : Space_1 N' →L[ℂ] Space_1 N) {S : Set (Space_1 N)} {S' : Set (Space_1 N')}
    (hS : ∀ p ∈ S', ι p ∈ S) {L : ℝ} {p q : Space_1 N'} (hc : ProjectiveKobayashiChain S' L p q) : ProjectiveKobayashiChain S L (ι p) (ι q) := by
  induction hc with
  | refl p c hc0 =>
    rw [map_smul]
    exact .refl _ c hc0
  | step L p X a c hX h_loc_9068 ha hc0 _ ih =>
    rw [map_smul]
    exact .step L (ι p) (ι ∘ X) a c (ι.differentiable.comp_differentiableOn hX)
      (fun z hz => hS _ (h_loc_9068 z hz)) ha hc0 ih

theorem projective_condition_pullback {N N' : ℕ} (ι : Space_1 N' →L[ℂ] Space_1 N) {S Δ : Set (Space_1 N)}
    {S' Δ' : Set (Space_1 N')} (h : height_exceptional_set_condition S Δ) (hS : ∀ p ∈ S', ι p ∈ S)
    (hΔ : ∀ p ∈ S', ι p ∈ Δ → p ∈ Δ')
    (hinj : ∀ p ∈ S', ∀ q ∈ S', ∀ c : ℂ, ι q = c • ι p → q = c • p) : height_exceptional_set_condition S' Δ' := by
  intro p hp q hq hpq
  rcases h (ι p) (hS p hp) (ι q) (hS q hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, projective_kobayashi_chain_map ι hS hL.2⟩ with ⟨c, hc⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨c, hinj p hp q hq c hc⟩
  · exact Or.inr ⟨hΔ p hp h1, hΔ q hq h2⟩

variable {M : ℕ} {K : Type} [Field K]

open Classical in
def exists_independent_subfamily_span_eq (b : Fin (M + 1)) (w : Fin (M + 1) → K) {R : Type} [Zero R] (v : Fin (M + 1) → R) :
    Fin (M + 1) → R :=
  fun i => if w i = 0 then 0 else v (Equiv.swap 0 b i)

def coordinate_linear_operator_1 (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Space_1 (M + 1) →L[ℂ] Space_1 (M + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := exists_independent_subfamily_span_eq b w
      map_add' := fun u v => by
        funext i
        simp only [exists_independent_subfamily_span_eq, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c v => by
        funext i
        simp only [exists_independent_subfamily_span_eq, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }

theorem coordinate_operator_apply (b : Fin (M + 1)) (w : Fin (M + 1) → K) (v : Space_1 (M + 1)) :
    coordinate_linear_operator_1 b w v = exists_independent_subfamily_span_eq b w v :=
  rfl

open Classical in
def filtration_polynomial_data (b : Fin (M + 1)) (w : Fin (M + 1) → K) : Fin (M + 1) → K :=
  fun j => if w (Equiv.swap 0 b j) = 0 then 1 else w (Equiv.swap 0 b j)

variable {b : Fin (M + 1)} {w : Fin (M + 1) → K}

theorem filtration_data_zero (hb : w b = 1) : filtration_polynomial_data b w 0 = 1 := by
  simp [filtration_polynomial_data, hb]

theorem filtration_polynomial_ne_zero (j : Fin (M + 1)) : filtration_polynomial_data b w j ≠ 0 := by
  unfold filtration_polynomial_data
  split_ifs with h
  exacts [one_ne_zero, h]

theorem filtration_data_recover : exists_independent_subfamily_span_eq b w (filtration_polynomial_data b w) = w := by
  funext i
  by_cases hi : w i = 0 <;> simp [exists_independent_subfamily_span_eq, filtration_polynomial_data, hi]

theorem filtration_data_mem (hb : w b = 1) (j : Fin (M + 1)) : ∃ i, filtration_polynomial_data b w j = w i := by
  by_cases h : w (Equiv.swap 0 b j) = 0
  · exact ⟨b, by simp [filtration_polynomial_data, h, hb]⟩
  · exact ⟨Equiv.swap 0 b j, by simp [filtration_polynomial_data, h]⟩

theorem filtration_data_eq_initial (hb : w b = 1) {j : Fin (M + 1)} (hj : w (Equiv.swap 0 b j) = 0) :
    filtration_polynomial_data b w j = filtration_polynomial_data b w 0 := by
  simp [filtration_polynomial_data, hj, hb]

theorem eq_zero_of_coordinate_kernel (hb : w b ≠ 0) {v : Space_1 (M + 1)} (wed_100 : ∀ j, w (Equiv.swap 0 b j) = 0 → v j = v 0)
    (h0 : exists_independent_subfamily_span_eq b w v = 0) : v = 0 := by
  have key : ∀ j, w (Equiv.swap 0 b j) ≠ 0 → v j = 0 := fun j hj => by
    have := congrFun h0 (Equiv.swap 0 b j)
    simpa [exists_independent_subfamily_span_eq, hj] using this
  have h_loc_19828 : v 0 = 0 := key 0 (by simpa using hb)
  funext j
  by_cases hj : w (Equiv.swap 0 b j) = 0
  · rw [wed_100 j hj, h_loc_19828]
    rfl
  · exact key j hj

open Classical in
def gram_form_eq_quadratic_of_sum {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k)
    (P : MvPolynomial (Option (Fin (M + 1))) ℤ) : MvPolynomial (Fin (M + 1)) k :=
  aeval (fun o : Option (Fin (M + 1)) => o.elim (C c) fun i => if w i = 0 then 0 else X (Equiv.swap 0 b i)) P

theorem weighted_homogeneous_specialization_1 {k : Type} [CommRing k] (b : Fin (M + 1)) (w : Fin (M + 1) → K) (c : k) {a : ℕ}
    {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) a) :
    (gram_form_eq_quadratic_of_sum b w c P).IsHomogeneous a :=
  ProjectiveHeights_1.aeval_is_homogeneous_of_weight hP fun o => by
    cases o with
    | none => exact isHomogeneous_C _ _
    | some i =>
      simp only [Option.elim]
      split_ifs
      exacts [isHomogeneous_zero _ _ _, isHomogeneous_X _ _]

theorem combined_theta_values_eval {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (b : Fin (M + 1))
    (w : Fin (M + 1) → K) (c : k) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) (v : Fin (M + 1) → A) :
    aeval v (gram_form_eq_quadratic_of_sum b w c P) = value_1 (algebraMap k A c) (exists_independent_subfamily_span_eq b w v) P := by
  rw [gram_form_eq_quadratic_of_sum, value_1, ← AlgHom.coe_restrictScalars' (R := ℤ) (aeval v), ← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o with
  | none => simp
  | some i => by_cases hi : w i = 0 <;> simp [exists_independent_subfamily_span_eq, hi]


def gen (M g : ℕ) (b : Fin (M + 1)) : Option (Fin (M + 1)) → Fin (intermediate_field_condition_holds_10.dim M g + 1) :=
  fun o => o.elim (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (b, 1)) fun i => intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, 0)

theorem aeval_rename_generator {R : Type} [CommRing R] (M g : ℕ) (b : Fin (M + 1))
    (z : Fin (intermediate_field_condition_holds_10.dim M g + 1) → R) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval z (rename (gen M g b) P) =
      value_1 (z (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (b, 1))) (fun i => z (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, 0))) P := by
  rw [aeval_rename, value_1]
  refine congrArg (fun f => aeval f P) (funext fun o => ?_)
  cases o <;> rfl

theorem bounded_rename_gen (M g : ℕ) (b : Fin (M + 1)) {h : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hP : Bounded_1 h P) : Bounded_1 h (rename (gen M g b) P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (intermediate_field_condition_holds_10.polynomial_size_rename_le _ _).trans hP.2⟩

theorem value_lift_rename {F : Type} [Field F] (M g : ℕ) {b : Fin (M + 1)} (θ : F) {y : Fin (M + 1) → F}
    (hb : y b ≠ 0) (P : MvPolynomial (Option (Fin (M + 1))) ℤ) :
    aeval (intermediate_field_condition_holds_10.lift M g b θ y) (rename (gen M g b) P) = value_1 θ ((y b)⁻¹ • y) P := by
  rw [aeval_rename_generator]
  congr 1
  · rw [intermediate_field_condition_holds_10.lift_coordinate_eq]
    simp [hb]
  · funext i
    rw [intermediate_field_condition_holds_10.lift_coordinate_eq]
    simp

theorem lifted_polynomial_condition {k : Type} [Field k] [Algebra k K] {g r e N : ℕ} (b : Fin (M + 1))
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} (hB : ∀ j, IsForm_1 g e (B j))
    {z : Fin (intermediate_field_condition_holds_10.dim M g + 1) → K} {t : K} {w : Fin (M + 1) → K}
    (hz : ∀ i l, z (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, l)) = t ^ (l : ℕ) * w i)
    {chart_repr_eventually_eq_comp : Fin r → MvPolynomial (Fin N) k} {x : Fin N → K} (hgx : ∀ j, aeval x (chart_repr_eventually_eq_comp j) = value_1 t w (B j))
    (hxz : ∀ c, ∃ i, x c = w i) {O : ValuationSubring K} {map_polynomial_family_comp : Fin (intermediate_field_condition_holds_10.dim M g + 1)}
    (hO : ∀ i, z i / z map_polynomial_family_comp ∈ O)
    (hoff : ∃ j, O.valuation (aeval (fun i => z i / z map_polynomial_family_comp)
      (intermediate_field_condition_holds_10.trdeg_of_independent_coordinate_polynomials M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))) = 1) :
    Log_1.OffBoundary_1 chart_repr_eventually_eq_comp e x O := by
  intro b' hb' _
  obtain ⟨j, hj⟩ := hoff
  obtain ⟨ist_101, hi1⟩ := hxz b'
  refine ⟨(finProdFinEquiv.symm j).1, ?_⟩
  rw [hi1] at hb' ⊢
  rw [hgx]
  have hw : ∀ i, z (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, 0)) = w i := fun i => by simpa using hz i 0
  set c := (finProdFinEquiv.symm j).2
  set j' := (finProdFinEquiv.symm j).1
  have exists_weighted_homogeneous_monic_relation : (B j').totalDegree ≤ g + 1 := by have := (hB j').2.1; omega
  have e1 : (fun i => z i / z map_polynomial_family_comp) = fun i => (z map_polynomial_family_comp)⁻¹ ^ (1 : Fin (intermediate_field_condition_holds_10.dim M g + 1) → ℕ) i * z i :=
    funext fun i => by simp [div_eq_inv_mul]
  rw [e1, ProjectiveHeights_1.aeval_weighted_homogeneous_smul (intermediate_field_condition_holds_10.comap_height_polynomial_homogeneous M g b c (B j') (hB j').1),
    intermediate_field_condition_holds_10.aeval_common_coordinate_indexing M g b c (B j') exists_weighted_homogeneous_monic_relation z t w hz] at hj
  have key : (z map_polynomial_family_comp)⁻¹ ^ (e + 1) * (w c * value_1 t w (B j')) =
      w c / z map_polynomial_family_comp * ((w ist_101 / z map_polynomial_family_comp) ^ e * (value_1 t w (B j') / w ist_101 ^ e)) := by
    have h1 : w ist_101 ^ e * (w ist_101 ^ e)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hb')
    calc (z map_polynomial_family_comp)⁻¹ ^ (e + 1) * (w c * value_1 t w (B j'))
        = (z map_polynomial_family_comp)⁻¹ ^ (e + 1) * (w c * value_1 t w (B j')) * (w ist_101 ^ e * (w ist_101 ^ e)⁻¹) := by rw [h1, mul_one]
      _ = _ := by ring
  rw [key, map_mul, map_mul, map_pow] at hj
  have hp : O.valuation (w c / z map_polynomial_family_comp) ≤ 1 := (O.valuation_le_one_iff _).mpr (by rw [← hw]; exact hO _)
  have hq : O.valuation (w ist_101 / z map_polynomial_family_comp) ^ e ≤ 1 :=
    pow_le_one' ((O.valuation_le_one_iff (w ist_101 / z map_polynomial_family_comp)).mpr (by rw [← hw]; exact hO _)) e
  calc (1 : O.ValueGroup) = _ := hj.symm
    _ ≤ 1 * (1 * O.valuation (value_1 t w (B j') / w ist_101 ^ e)) := mul_le_mul' hp (mul_le_mul' hq le_rfl)
    _ = _ := by rw [one_mul, one_mul]

theorem number_field_polynomial_estimate_55 {F : Type} [Field F] [NumberField F] (h_arg_8745 : Log_1.bombieri_lang_height_bound_1) (contains_special_linear_2 : residue_model_condition_of_off_boundary)
    {g r s e a' t : ℕ} {E : Fin s → MvPolynomial (Option (Fin (M + 1))) ℤ} {a : Fin s → ℕ}
    {B : Fin r → MvPolynomial (Option (Fin (M + 1))) ℤ} {h : MvPolynomial (Option (Fin (M + 1))) ℤ}
    (hE : ∀ i, IsForm_1 g (a i) (E i)) (hB : ∀ j, IsForm_1 g e (B j)) (hh : IsForm_1 t a' h)
    (σ : F →+* ℂ) (θ : F) (hθ : Exceptional_1 g ![θ])
    (h_loc_13571 : height_exceptional_set_condition (con_100 (σ θ) E B) {x | value_1 (σ θ) x h = 0}) {y : Fin (M + 1) → F}
    (h_loc_18099 : ∀ i, value_1 θ y (E i) = 0) (h_mem_824 : ∃ j, value_1 θ y (B j) ≠ 0) (hyh : value_1 θ y h ≠ 0)
    {b : Fin (M + 1)} (hb : y b ≠ 0) {g' : ℕ} (hg' : g + 2 ≤ g') (X : EquivariantResidueModel (intermediate_field_condition_holds_10.dim M g))
    (h_loc_22134 : 0 < X.n) (commuting_matrix_polynomial_relation : Specialises_1 X.x (intermediate_field_condition_holds_10.lift M g b θ y))
    (hrel : ∀ ρ, Bounded_1 g' ρ → aeval (intermediate_field_condition_holds_10.lift M g b θ y) ρ = 0 → aeval X.x ρ = 0) :
    residue_model_polynomial_condition X fun j : Fin (r * (M + 1)) =>
      intermediate_field_condition_holds_10.trdeg_of_independent_coordinate_polynomials M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1) := by
  have noe_100 : ∀ {h : ℕ} {ρ : MvPolynomial (Fin (intermediate_field_condition_holds_10.dim M g + 1)) ℤ}, h ≤ g' → Bounded_1 h ρ →
      Bounded_1 g' ρ :=
    fun hh hρ => ⟨hρ.1.trans hh, hρ.2.trans (Nat.pow_le_pow_right (by norm_num) hh)⟩
  have hw : ∀ i l, intermediate_field_condition_holds_10.lift M g b θ y (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, l)) = θ ^ (l : ℕ) * ((y b)⁻¹ • y) i :=
    intermediate_field_condition_holds_10.lift_coordinate_eq M g b θ y
  have hwb : ((y b)⁻¹ • y) b = 1 := by simp [hb]
  set t' := X.x (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (b, 1)) with ht'
  have hx0 : X.x (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (b, 0)) = 1 := by rw [intermediate_field_condition_holds_10.coordinate_index_base_eq_zero]; exact X.one
  have hx : ∀ i l, X.x (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, l)) = t' ^ (l : ℕ) * X.x (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, 0)) := by
    intro i l
    have h := hrel (intermediate_field_condition_holds_10.rel M g b i l) (noe_100 hg' (intermediate_field_condition_holds_10.bounded_relation_of_bounded_pair M g b i l)) (by
      simp only [intermediate_field_condition_holds_10.rel, map_sub, map_mul, map_pow, aeval_X, hw, hwb]
      simp)
    simp only [intermediate_field_condition_holds_10.rel, map_sub, map_mul, map_pow, aeval_X, hx0] at h
    simp only [pow_one, one_pow, mul_one] at h
    rw [sub_eq_zero] at h
    rw [h]
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_arg_3642⟩ := hθ
  have hint : IsIntegral ℚ t' := by
    have h := hrel (rename (fun _ => intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (b, 1)) H)
      (noe_100 (by omega) ⟨(totalDegree_rename_le _ _).trans h_loc_24104.1, (intermediate_field_condition_holds_10.polynomial_size_rename_le _ _).trans h_loc_24104.2⟩) (by
        have hc : (intermediate_field_condition_holds_10.lift M g b θ y ∘ fun _ => intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (b, 1)) = ![θ] := by
          funext o
          fin_cases o
          simp [hw, hwb]
        rw [aeval_rename, hc]
        exact h_arg_3642)
    rw [aeval_rename] at h
    exact intermediate_field_condition_holds_10.integral_of_univariate_relation t' H h_ne_zero_173 h
  have scaled_root_bound : σ θ ∈ (minpoly ℚ t').aroots ℂ := by
    refine intermediate_field_condition_holds_10.embedding_mem_minpoly_roots t' θ σ hint fun P hP => ?_
    have e1 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval X.x)
      (MvPolynomial.X (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (b, 1)) : MvPolynomial (Fin (intermediate_field_condition_holds_10.dim M g + 1)) ℤ) P
    have e2 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (intermediate_field_condition_holds_10.lift M g b θ y))
      (MvPolynomial.X (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (b, 1)) : MvPolynomial (Fin (intermediate_field_condition_holds_10.dim M g + 1)) ℤ) P
    rw [aeval_X] at e1 e2
    have h := commuting_matrix_polynomial_relation _ (by rw [← e1]; exact hP)
    rw [← e2, hw, hwb] at h
    simpa using h
  let σ' : (IntermediateField.adjoin ℚ {t'}) →ₐ[ℚ] ℂ :=
    (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨σ θ, scaled_root_bound⟩
  have hσ' : σ' (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ :=
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {t'}) := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField (IntermediateField.adjoin ℚ {t'}) := ⟨⟩
  let _ : Algebra (IntermediateField.adjoin ℚ {t'}) ℂ := σ'.toRingHom.toAlgebra
  have h_le_8713 : algebraMap (IntermediateField.adjoin ℚ {t'}) X.K (IntermediateField.AdjoinSimple.gen ℚ t') = t' :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℚ t'
  have h_loc_19548 : algebraMap (IntermediateField.adjoin ℚ {t'}) ℂ (IntermediateField.AdjoinSimple.gen ℚ t') = σ θ := hσ'
  have trace_bound_of_entry_bounds : HasTrdeg_1 (IntermediateField.adjoin ℚ {t'}) X.K X.n := by
    have : Algebra.IsAlgebraic ℚ (IntermediateField.adjoin ℚ {t'}) := Algebra.IsAlgebraic.of_finite _ _
    exact ⟨X.x ∘ X.T, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (IntermediateField.adjoin ℚ {t'})).mp X.basis⟩
  obtain ⟨v0, height_cons_one_le_sum⟩ : ∃ v0 : Fin (M + 1) → X.K, ∀ i, X.x (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, 0)) = v0 i :=
    ⟨_, fun _ => rfl⟩
  have hz : ∀ i l, X.x (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b (i, l)) = t' ^ (l : ℕ) * v0 i := fun i l => by rw [hx, height_cons_one_le_sum]
  have hvb : v0 b = 1 := by rw [← height_cons_one_le_sum, hx0]
  have com_102 : ∀ P, aeval X.x (rename (gen M g b) P) = value_1 t' v0 P := fun P => by
    rw [aeval_rename_generator]
    congr 1
    funext i
    exact height_cons_one_le_sum i
  have hlift : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      aeval (intermediate_field_condition_holds_10.lift M g b θ y) (rename (gen M g b) P) = (y b)⁻¹ ^ c * value_1 θ y P :=
    fun hP => by rw [value_lift_rename M g θ hb, ProjectiveHeights_1.value_smul_of_weighted_homogeneous hP]
  have h_le_3177 : ∀ i, value_1 t' v0 (E i) = 0 := fun i => by
    rw [← com_102]
    refine hrel _ (noe_100 (by omega) (bounded_rename_gen M g b (hE i).2)) ?_
    rw [hlift (hE i).1, h_loc_18099 i, mul_zero]
  have eva_108 : ∀ {c : ℕ} {P : MvPolynomial (Option (Fin (M + 1))) ℤ},
      P.IsWeightedHomogeneous (fun o : Option (Fin (M + 1)) => o.elim 0 fun _ => 1) c →
      value_1 θ y P ≠ 0 → value_1 t' v0 P ≠ 0 := fun {c P} hP hP0 h0 => by
    have h1 := commuting_matrix_polynomial_relation (rename (gen M g b) P) (by rw [com_102]; exact h0)
    rw [hlift hP] at h1
    exact hP0 ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ (inv_ne_zero hb)))
  have hadj : IntermediateField.adjoin (IntermediateField.adjoin ℚ {t'}) (Set.range (filtration_polynomial_data b v0)) = ⊤ := by
    refine eq_top_iff.mpr fun z _ => ?_
    have hz' : z ∈ IntermediateField.adjoin ℚ (Set.range X.x) := by rw [X.top]; trivial
    refine (IntermediateField.mem_restrictScalars _).mp (IntermediateField.adjoin_le_iff.mpr ?_ hz')
    rintro _ ⟨m, rfl⟩
    obtain ⟨⟨i, l⟩, rfl⟩ := (intermediate_field_condition_holds_10.exists_common_coordinate_indexing M g b).surjective m
    rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars, hz]
    refine mul_mem (pow_mem ?_ _) ?_
    · rw [← h_le_8713]
      exact IntermediateField.algebraMap_mem _ _
    · by_cases hi : v0 i = 0
      · rw [hi]
        exact zero_mem _
      · refine IntermediateField.subset_adjoin _ _ ⟨Equiv.swap 0 b i, ?_⟩
        simp [filtration_polynomial_data, hi]
  let Y : ProjectiveImageCriterion (IntermediateField.adjoin ℚ {t'}) X.K := ⟨M, filtration_polynomial_data b v0, filtration_data_zero hvb, filtration_polynomial_ne_zero, hadj⟩
  have complex_function_pairing : ∀ P, aeval (filtration_polynomial_data b v0) (gram_form_eq_quadratic_of_sum b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = value_1 t' v0 P :=
    fun P => by
    rw [combined_theta_values_eval, h_le_8713, filtration_data_recover]
  have h_loc_8916 : ∀ P (u : Space_1 (M + 1)),
      aeval u (gram_form_eq_quadratic_of_sum b v0 (IntermediateField.AdjoinSimple.gen ℚ t') P) = value_1 (σ θ) (coordinate_linear_operator_1 b v0 u) P :=
    fun P u => by rw [combined_theta_values_eval, h_loc_19548, coordinate_operator_apply]
  have coefficient_linear_map_3 : ∀ u : Space_1 (M + 1), dyadic_derivation_condition.point_character_compatible Y u → ∀ j, v0 (Equiv.swap 0 b j) = 0 → u j = u 0 := by
    intro u hu j hj
    have h1 := hu.2
      (MvPolynomial.X j - MvPolynomial.X 0 : MvPolynomial (Fin (M + 1)) (IntermediateField.adjoin ℚ {t'})) 1
      ((isHomogeneous_X _ _).sub (isHomogeneous_X _ _)) (by
        simp only [map_sub, aeval_X]
        exact sub_eq_zero.mpr (filtration_data_eq_initial hvb hj))
    simpa [sub_eq_zero] using h1
  have hb1 : v0 b ≠ 0 := by rw [hvb]; exact one_ne_zero
  have h_loc_6239 : height_exceptional_set_condition {u : Space_1 (Y.M + 1) | dyadic_derivation_condition.point_character_compatible Y u ∧
      ∃ l, aeval u (gram_form_eq_quadratic_of_sum b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l)) ≠ 0}
      {u | aeval u (gram_form_eq_quadratic_of_sum b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) = 0} := by
    refine projective_condition_pullback (coordinate_linear_operator_1 b v0) h_loc_13571 ?_ ?_ ?_
    · rintro u ⟨hu, l, hl⟩
      refine ⟨fun h0 => hu.1 (eq_zero_of_coordinate_kernel hb1 (coefficient_linear_map_3 u hu) h0), fun i => ?_, l, ?_⟩
      · rw [← h_loc_8916]
        exact hu.2 _ _ (weighted_homogeneous_specialization_1 b v0 _ (hE i).1) ((complex_function_pairing _).trans (h_le_3177 i))
      · rwa [← h_loc_8916]
    · rintro u - hu
      show aeval u _ = 0
      rw [h_loc_8916]
      exact hu
    · rintro p ⟨hp, -⟩ q ⟨hq, -⟩ c hc
      have h0 := eq_zero_of_coordinate_kernel (v := q - c • p) hb1
        (fun j hj => by simp only [Pi.sub_apply, Pi.smul_apply, coefficient_linear_map_3 q hq j hj, coefficient_linear_map_3 p hp j hj])
        (by rw [← coordinate_operator_apply, map_sub, map_smul, hc, sub_self])
      exact sub_eq_zero.mp h0
  have exh_100 := h_arg_8745 (IntermediateField.adjoin ℚ {t'}) X.K Y X.n r e a'
    (fun l => gram_form_eq_quadratic_of_sum b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (gram_form_eq_quadratic_of_sum b v0 (IntermediateField.AdjoinSimple.gen ℚ t') h) h_loc_22134 trace_bound_of_entry_bounds
    (fun l => weighted_homogeneous_specialization_1 b v0 _ (hB l).1)
    (by
      obtain ⟨j, hj⟩ := h_mem_824
      exact ⟨j, fun h0 => eva_108 (hB j).1 hj ((complex_function_pairing (B j)).symm.trans h0)⟩)
    (weighted_homogeneous_specialization_1 b v0 _ hh.1) (fun h0 => eva_108 hh.1 hyh ((complex_function_pairing h).symm.trans h0)) h_loc_6239
  exact contains_special_linear_2 (intermediate_field_condition_holds_10.dim M g) (r * (M + 1)) (M + 1) r e X _ (IntermediateField.adjoin ℚ {t'})
    (fun l => gram_form_eq_quadratic_of_sum b v0 (IntermediateField.AdjoinSimple.gen ℚ t') (B l))
    (filtration_polynomial_data b v0) h_loc_22134 exh_100 fun O map_polynomial_family_comp h_le_1228 residue_pair_value_1 => lifted_polynomial_condition b hB hz (fun j => complex_function_pairing (B j)) (filtration_data_mem hvb)
      h_le_1228.2.2 residue_pair_value_1

end number_field_specialization_2

open number_field_specialization_2 in
theorem number_field_specialization_2 : valued_polynomial_bound_lifting := by
  intro _ h_arg_8745 contains_special_linear_2 G G' h_le_8207 h_loc_19122 g M r s e a' t E a B h hMr hE hB hh F _ _ σ θ hθ h_loc_13571 y hy hyh
  obtain ⟨hy0, h_loc_18099, h_mem_824⟩ := hy
  obtain ⟨b, analytic_polynomial_condition_of_special_linear⟩ := Function.ne_iff.mp hy0
  have hb : y b ≠ 0 := analytic_polynomial_condition_of_special_linear
  have hg2 : g + 2 ≤ (g + 2) ^ (g + 3) := Nat.le_self_pow (by omega) _
  have h_loc_5004 : Data_1 ((g + 2) ^ (g + 3))
      (fun j : Fin (r * (M + 1)) => intermediate_field_condition_holds_10.trdeg_of_independent_coordinate_polynomials M g b (finProdFinEquiv.symm j).2
        (B (finProdFinEquiv.symm j).1)) (fun _ => e + 1) ![] := by
    refine ⟨intermediate_field_condition_holds_10.auxiliary_index_card_le g M r hMr, fun j => ⟨intermediate_field_condition_holds_10.comap_height_polynomial_homogeneous _ _ _ _ _
      (hB _).1, ?_, ?_⟩, fun i => Fin.elim0 i⟩
    · exact (intermediate_field_condition_holds_10.total_degree_filtration_transform_le _ _ _ _ _).trans
        (by have := (hB (finProdFinEquiv.symm j).1).2.1; omega)
    · exact (intermediate_field_condition_holds_10.height_filtration_transform_le _ _ _ _ _).trans ((hB _).2.2.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have h_ne_zero_1007 : intermediate_field_condition_holds_10.lift M g b (θ : F) y 0 = 1 := by
    rw [← intermediate_field_condition_holds_10.coordinate_index_base_eq_zero M g b, intermediate_field_condition_holds_10.lift_coordinate_eq]; simp [hb]
  have h_exists_33 : ∃ j, aeval (intermediate_field_condition_holds_10.lift M g b (θ : F) y)
      (intermediate_field_condition_holds_10.trdeg_of_independent_coordinate_polynomials M g b (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1)) ≠ 0 := by
    obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := h_mem_824
    refine ⟨finProdFinEquiv (eventually_eq_of_equal_invariants, b), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [intermediate_field_condition_holds_10.aeval_comap_height_polynomial_lift M g b b (θ : F) y (B eventually_eq_of_equal_invariants) (hB eventually_eq_of_equal_invariants)]
    simp [hb, hj0]
  rcases h_loc_19122 ((g + 2) ^ (g + 3)) (intermediate_field_condition_holds_10.dim M g) (r * (M + 1)) _ _ h_loc_5004 F
      (intermediate_field_condition_holds_10.lift M g b (θ : F) y) h_ne_zero_1007 h_exists_33 with key | ⟨X, h_loc_22134, -, commuting_matrix_polynomial_relation, hrel, hnot⟩
  swap
  · exact absurd (number_field_polynomial_estimate_55 h_arg_8745 contains_special_linear_2 hE hB hh σ (θ : F) hθ h_loc_13571 h_loc_18099 h_mem_824 hyh hb hg2 X h_loc_22134 commuting_matrix_polynomial_relation hrel) hnot
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hG := intermediate_field_condition_holds_10.combine_iterate_bounds G G' h_le_8207 g (finrank ℚ F) hd
  have hne_106 : G ((g + 2) ^ (g + 3)) ≤ G' g := by
    obtain ⟨⟨hmono, hlo_168⟩, exists_strip_exp_power⟩ := h_le_8207
    have local_valuation_transfer_of_variable_family : ∀ x, x ≤ G x := fun x =>
      le_trans (le_trans (by omega) (Nat.le_self_pow (by omega) (x + 2))) (hlo_168 x)
    have h1 : (g + 2) ^ (g + 3) ≤ G (G g) := by
      calc (g + 2) ^ (g + 3) ≤ (g + 1 + 2) ^ (g + 1 + 2) := by
            rw [show g + 1 + 2 = g + 3 by omega]
            exact Nat.pow_le_pow_left (by omega) _
        _ ≤ G (g + 1) := hlo_168 (g + 1)
        _ ≤ G (G g) := hmono (le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2)) |>.trans (hlo_168 g))
    have h_monic_17 := hmono.monotone_iterate_of_le_map (local_valuation_transfer_of_variable_family g)
    calc G ((g + 2) ^ (g + 3)) ≤ G (G (G g)) := hmono h1
      _ = G^[3] g := rfl
      _ ≤ G^[99] g := h_monic_17 (by norm_num)
      _ ≤ G' g := exists_strip_exp_power g
  have hc := intermediate_field_condition_holds_10.period_series_relation g θ B (fun _ => e) hB y b hb h_mem_824
  have h_le_1186 : 0 ≤ count_1 (fun j : Fin (r * (M + 1)) => intermediate_field_condition_holds_10.trdeg_of_independent_coordinate_polynomials M g b
      (finProdFinEquiv.symm j).2 (B (finProdFinEquiv.symm j).1))
      (fun _ => e + 1) (intermediate_field_condition_holds_10.lift M g b (θ : F) y) :=
    finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| := by
    refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
  calc logHeight y ≤ logHeight (intermediate_field_condition_holds_10.lift M g b (θ : F) y) :=
        intermediate_field_condition_holds_10.log_height_le_lift_1 M g b (θ : F) y hb
    _ ≤ _ := key
    _ ≤ _ := add_le_add (mul_le_mul (by exact_mod_cast hne_106) hc h_le_1186 (by positivity))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hG) (by linarith))

end w_arith.ValuedPolynomialExtensions
