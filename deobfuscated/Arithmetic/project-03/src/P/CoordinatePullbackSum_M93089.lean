module
public import P.PeriodPointOpenSetCondition_M48316

public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry Opposite

namespace AbelianVariety_1

variable {F : Type} [Field F]

private def point_value_alg_hom {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (hP : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ hP ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

private lemma section_value_eq_point_hom {R : Type} [CommRing R] {Y : Scheme}
    (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (hP : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValue_1 P U s = point_value_alg_hom P U hP s := by
  simp only [sectionValue_1, hP, ↓reduceDIte]
  rfl

private lemma section_value_restrict_1 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U W : Y.Opens} (hWU : W ≤ U) (hW : ⊤ ≤ P ⁻¹ᵁ W) (s : Γ(Y, U)) :
    sectionValue_1 P W (Y.presheaf.map (homOfLE hWU).op s) = sectionValue_1 P U s := by
  rw [section_value_eq_point_hom P W hW, section_value_eq_point_hom P U (hW.trans
    ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le)]
  have hc : Y.presheaf.map (homOfLE hWU).op ≫ P.appLE W ⊤ hW = P.appLE U ⊤
      (hW.trans ((TopologicalSpace.Opens.map P.base).map (homOfLE hWU)).le) :=
    Scheme.Hom.map_appLE _ _ _
  simp only [point_value_alg_hom, ← hc]
  rfl

private def constant_section (A : AbelianVariety_1 F) (W : A.toOver.left.Opens) (a : F) :
    Γ(A.toOver.left, W) :=
  A.toOver.left.presheaf.map (homOfLE le_top).op
    (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a))

private lemma germ_constant_section (A : AbelianVariety_1 F) (W : A.toOver.left.Opens) [Nonempty W]
    (a : F) : A.toOver.left.germToFunctionField W (constant_section A W a) =
      algebraMap F A.coordinate_field_of_two_families a := by
  rw [constant_section, RingHom.algebraMap_toAlgebra]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma section_value_constant (A : AbelianVariety_1 F) {σ : F →+* ℂ}
    (P : specOver_1 σ ⟶ A.toOver) (W : A.toOver.left.Opens) (hW : ⊤ ≤ P.left ⁻¹ᵁ W)
    (a : F) : sectionValue_1 P.left W (constant_section A W a) = σ a := by
  rw [constant_section, section_value_restrict_1 _ _ hW, section_value_eq_point_hom _ ⊤ le_top]
  have hw := Over.w P
  simp only [point_value_alg_hom, CommRingCat.hom_comp, RingHom.comp_apply]
  have key : ∀ e, P.left.appLE ⊤ ⊤ e = P.left.appTop :=
    fun _ => Scheme.Hom.appLE_eq_app _
  have hc : A.toOver.hom.appTop ≫ P.left.appTop =
      (Spec.map (CommRingCat.ofHom σ)).appTop := by
    rw [← Scheme.Hom.comp_appTop, hw]
    rfl
  erw [key]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, hc,
    Scheme.ΓSpecIso_naturality]
  simp

private lemma preimage_finset_inf {X Y : Scheme} (g : X ⟶ Y) {ι : Type} (s : Finset ι)
    (U : ι → Y.Opens) (h : ∀ i ∈ s, ⊤ ≤ g ⁻¹ᵁ U i) : ⊤ ≤ g ⁻¹ᵁ s.inf U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact le_inf (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma germ_restrict_to_function_field (A : AbelianVariety_1 F) {U W : A.toOver.left.Opens} [Nonempty U]
    [Nonempty W] (hWU : W ≤ U) (s : Γ(A.toOver.left, U)) :
    A.toOver.left.germToFunctionField W (A.toOver.left.presheaf.map (homOfLE hWU).op s) =
      A.toOver.left.germToFunctionField U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

private lemma section_linear_combination_value (A : AbelianVariety_1 F) {σ : F →+* ℂ} {m : ℕ}
    (Q : specOver_1 σ ⟶ A.toOver) {f : A.coordinate_field_of_two_families} {e : Fin m → A.coordinate_field_of_two_families}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.coordinate_field_of_two_families (a k) * e k)
    {U : A.toOver.left.Opens} [Nonempty U] {s : Γ(A.toOver.left, U)}
    (hs : A.toOver.left.germToFunctionField U s = f) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ U)
    {translation_domain_condition : Fin m → A.toOver.left.Opens} [∀ k, Nonempty (translation_domain_condition k)] {is_semisimple_ad_of_commuting : ∀ k, Γ(A.toOver.left, translation_domain_condition k)}
    (hss : ∀ k, A.toOver.left.germToFunctionField (translation_domain_condition k) (is_semisimple_ad_of_commuting k) = e k)
    (h_mem_811 : ∀ k, ⊤ ≤ Q.left ⁻¹ᵁ translation_domain_condition k) :
    sectionValue_1 Q.left U s = ∑ k, σ (a k) * sectionValue_1 Q.left (translation_domain_condition k) (is_semisimple_ad_of_commuting k) := by
  let W : A.toOver.left.Opens := U ⊓ Finset.univ.inf translation_domain_condition
  have hWU : W ≤ U := inf_le_left
  have h_le_2487 : ∀ k, W ≤ translation_domain_condition k := fun k => inf_le_right.trans (Finset.inf_le (Finset.mem_univ k))
  have hQW : ⊤ ≤ Q.left ⁻¹ᵁ W :=
    le_inf hQ (preimage_finset_inf _ _ _ fun k _ => h_mem_811 k)
  obtain ⟨x₀⟩ : Nonempty (Spec (.of ℂ)) := inferInstance
  have : Nonempty W := ⟨⟨Q.left.base x₀, hQW (by simp)⟩⟩
  have hd : A.toOver.left.presheaf.map (homOfLE hWU).op s -
      ∑ k, constant_section A W (a k) * A.toOver.left.presheaf.map (homOfLE (h_le_2487 k)).op (is_semisimple_ad_of_commuting k) = 0 := by
    apply A.toOver.left.germToFunctionField_injective W
    rw [map_sub, map_sum, map_zero, germ_restrict_to_function_field, hs, hf, sub_eq_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, germ_constant_section, germ_restrict_to_function_field, hss]
  have wed_100 := congrArg (point_value_alg_hom Q.left W hQW) hd
  rw [map_sub, map_sum, map_zero, sub_eq_zero] at wed_100
  rw [← section_value_restrict_1 Q.left hWU hQW, section_value_eq_point_hom Q.left W hQW, wed_100]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ← section_value_eq_point_hom _ _ hQW, ← section_value_eq_point_hom _ _ hQW,
    section_value_restrict_1 _ _ hQW, section_value_constant _ _ _ hQW]

private lemma coordinate_pullback_sum (A : AbelianVariety_1 F) {σ : F →+* ℂ} {n m : ℕ}
    (ψ : (Fin n → ℂ) → A.poi_100 σ) {V : Set (Fin n → ℂ)} {f : A.coordinate_field_of_two_families}
    {h : (Fin n → ℂ) → ℂ} {e : Fin m → A.coordinate_field_of_two_families} {he : Fin m → (Fin n → ℂ) → ℂ}
    (a : Fin m → F) (hf : f = ∑ k, algebraMap F A.coordinate_field_of_two_families (a k) * e k)
    (transform_lift_condition_1 : A.is_coordinate_pullback ψ f h V) (lattice_hermite_polynomial : ∀ k, A.is_coordinate_pullback ψ (e k) (he k) V) :
    ∀ z ∈ V, h z = ∑ k, σ (a k) * he k z := by
  intro z hz
  obtain ⟨U, hU, s, hs, intermediate_field_valuation_condition_holds_3⟩ := transform_lift_condition_1
  choose translation_domain_condition hUs is_semisimple_ad_of_commuting hss h_arg_656 using lattice_hermite_polynomial
  rw [(intermediate_field_valuation_condition_holds_3 z hz).2]
  simp only [fun k => (h_arg_656 k z hz).2]
  exact section_linear_combination_value A (Additive.toMul (ψ z)) a hf hs (intermediate_field_valuation_condition_holds_3 z hz).1 hss
    fun k => (h_arg_656 k z hz).1

end AbelianVariety_1

open AbelianVariety_1

private lemma local_section_matrix_bound (hI : linear_independent_coordinate_pullbacks) (F : Type)
    [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ) (hM : 0 < M) (hu : AbelianExponentialMap t u)
    (hN : N.det ≠ 0) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.coordinate_field_of_two_families) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.is_coordinate_pullback (A.matrix_period_point u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0 := by
  let := σ.toAlgebra
  intro n
  induction n with
  | zero => intro c f h V _ _ _ _ _ k; exact k.elim0
  | succ n ih =>
    intro c f h V hV eva_108 hc hf hsum
    by_cases hfi : LinearIndependent F f
    · exact absurd (hI F A σ U t u N M hM hu hN (n + 1) c f h V hV eva_108 hfi hf hsum 0)
        (hc.ne_zero 0)
    obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.mp hfi
    let b : Fin n → F := fun j => -g (i.succAbove j) / g i
    have hfi' : f i = ∑ j, algebraMap F A.coordinate_field_of_two_families (b j) * f (i.succAbove j) := by
      rw [Fin.sum_univ_succAbove _ i] at hg
      have h1 : g i • f i = -∑ j, g (i.succAbove j) • f (i.succAbove j) :=
        eq_neg_of_add_eq_zero_left hg
      rw [← inv_smul_smul₀ hgi (f i), h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← neg_smul, Algebra.smul_def]
      congr 2
      simp only [b]
      ring
    have hfv := coordinate_pullback_sum A _ b hfi' (hf i) fun j => hf (i.succAbove j)
    let c' : Fin n → ℂ := fun j => c (i.succAbove j) + σ (b j) * c i
    have hsum' : ∀ z ∈ V, ∑ j, c' j * h (i.succAbove j) z = 0 := by
      intro z hz
      have h2 := hsum z hz
      rw [Fin.sum_univ_succAbove _ i, hfv z hz, Finset.mul_sum] at h2
      rw [← h2, add_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c']
      ring
    have hc' : LinearIndependent F c' := by
      refine Fintype.linearIndependent_iff.mpr fun μ hμ j => ?_
      let ν : Fin (n + 1) → F := Fin.insertNth i (∑ j, μ j * b j) μ
      have key : ∑ k, ν k • c k = ∑ j, μ j • c' j := by
        rw [Fin.sum_univ_succAbove _ i]
        simp only [ν, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, c',
          Algebra.smul_def, RingHom.algebraMap_toAlgebra, map_sum, map_mul, mul_add,
          Finset.sum_add_distrib, Finset.sum_mul]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hμ] at key
      have h3 := Fintype.linearIndependent_iff.mp hc ν key (i.succAbove j)
      simpa [ν] using h3
    have ih' := ih c' (fun j => f (i.succAbove j)) (fun j => h (i.succAbove j)) V hV eva_108 hc'
      (fun j => hf (i.succAbove j)) hsum'
    intro k
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
    · rw [hfi']
      simp [ih']
    · exact ih' j

theorem scheme_differential_criterion : scheme_differential_extension :=
  fun hI F _ A σ U t u N M hM hu hN => local_section_matrix_bound hI F A σ U t u N M hM hu hN

end w_arith.AbelianHeights_1
