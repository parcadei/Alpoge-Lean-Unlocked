module
public import P.AevalIntMemIntermediateField_M79385
public import P.AevalSpecialise_M16898
public import P.AlgOfSizeMono_M37804
public import P.ExistsEmbeddingTensorRetraction_M28989
public import P.ImageSumIndexSet_M78684
public import P.ValueDerivationAdd_M94844
public import P.Jump_M35996
public import P.AlgebraicIndependentIffRat_M57073
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace growth_duality_valuation_bound

section Linear
variable {E : Type} [Field E] {g m : ℕ}

def selected_coordinate (e : Fin m → Fin g → E) (σ : Fin m → Fin g) (i a : Fin g) : E :=
  (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0

theorem equations_iff_mem_span (e : Fin m → Fin g → E) (σ : Fin m → Fin g)
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0) (M : Type) [Field M] [Algebra E M] (v : Fin g → M) :
    (∀ i, ∑ a, selected_coordinate e σ i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  have homogeneous_pred : ∀ i, ∑ a, selected_coordinate e σ i a • v a = v i - ∑ s, e s i • v (σ s) := by
    intro i
    simp only [selected_coordinate, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [homogeneous_pred, sub_eq_zero]
  constructor
  · intro h
    have wed_100 : v = ∑ s, v (σ s) • fun a => algebraMap E M (e s a) := by
      funext a
      rw [h a]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
    rw [wed_100]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro wed_100
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 wed_100
    have hc : ∀ s', (∑ s, c s • fun a => algebraMap E M (e s a)) (σ s') = c s' := by
      intro s'
      simp [Finset.sum_apply, hδ]
    intro a
    simp only [hc]
    simp [Finset.sum_apply, Algebra.smul_def, mul_comm]

end Linear

theorem finite_derivation_apply {R A M ι : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
    [Module A M] [Module R M] (t : Finset ι) (f : ι → Derivation R A M) (x : A) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

theorem generated_coordinate_membership (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (θ : S.k) (ξ : Fin (S.r + 1) → Ω) {x : Ω}
    (hx : x ∈ gen fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) :
    x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hle : gen (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) ≤
      (IntermediateField.adjoin S.E (Set.range ξ)).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases j with _ | l
    · change algebraMap S.k Ω θ ∈ IntermediateField.adjoin S.E (Set.range ξ)
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact IntermediateField.algebraMap_mem _ _
    · change ξ l ∈ IntermediateField.adjoin S.E (Set.range ξ)
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  exact hle hx

theorem span_coordinate_expansion {E K : Type} [Field E] [Field K] [Algebra E K] {g m q : ℕ} (f : Fin m → Fin g → E)
    (e' : Fin q → Fin g → E) (σ' : Fin q → Fin g) (hf : ∀ j, f j = ∑ s, f j (σ' s) • e' s) {v : Fin g → K}
    (wed_100 : v ∈ Submodule.span K (Set.range fun j a => algebraMap E K (f j a))) :
    v = ∑ s, v (σ' s) • fun a => algebraMap E K (e' s a) := by
  induction wed_100 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    funext a
    have ha := congrArg (algebraMap E K) (congrFun (hf j) a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at ha ⊢
    exact ha
  | zero => simp
  | add x y _ _ hx hy =>
    calc x + y = (∑ s, x (σ' s) • fun a => algebraMap E K (e' s a)) +
          ∑ s, y (σ' s) • fun a => algebraMap E K (e' s a) := congrArg₂ (· + ·) hx hy
      _ = _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    calc c • x = c • ∑ s, x (σ' s) • fun a => algebraMap E K (e' s a) := congrArg _ hx
      _ = _ := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem derivation_basis_formula {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {y : σ → K} (hy : IsTranscendenceBasis F y) (b : σ → Derivation F K K)
    (hb : ∀ i j, b i (y j) = if i = j then 1 else 0) (D : Derivation F K K) : D = ∑ i, D (y i) • b i := by
  classical
  ext f
  have h := IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D - ∑ i, D (y i) • b i) (S := Set.range y) (by
    rintro _ ⟨j, rfl⟩
    simp [Finset.sum_apply, hb]) (hy.isAlgebraic_field.isAlgebraic f)
  rw [Derivation.sub_apply, sub_eq_zero] at h
  exact h

theorem alg_of_size_of_idempotent {K : Type} [Field K] [CharZero K] {τ : Type} (y : τ → K) {n : ℕ} (hn : 3 ≤ n)
    {c : K} (hc : c * c = c) : Alg_102 n y c := by
  refine ⟨X none * X none - X none, fun h => ?_, ?_, by simp [hc]⟩
  · have := congrArg (eval fun _ => (2 : ℤ)) h
    simp at this
  · exact (((degree_coeff_bound_variable _).mul (degree_coeff_bound_variable _)).fg_adjoin_and_is_transcendence_basis ((degree_coeff_bound_variable _).mono (by norm_num))).mono (by omega)

variable (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}

theorem derivation_coordinate_eq (hP : P.BaseChangeCompatibility ξ) (ho : S.ω.projective_chart_condition_1 o ξ) (D : Derivation S.E Ω Ω) :
    S.point_derivation_coordinate D P = intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o ξ D := by
  funext a
  rw [SmoothHomogeneousPresentation.point_derivation_coordinate, HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.sum_assignment_terms S.G S.homogeneous a _ hP ho]
  rfl

theorem chart_derivation_coordinates (hP : P.BaseChangeCompatibility ξ) (ho : S.ω.projective_chart_condition_1 o ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω)
    (σ : Fin q → Fin S.ω.g) (he : ∀ s, e s ∈ LinearMap.range (intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o ξ))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hlo_136 : ∀ v ∈ LinearMap.range (intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o ξ), v = ∑ s, v (σ s) • e s)
    (D : Derivation S.E Ω Ω) :
    derivation_coordinate_condition_1 (fun D : Derivation S.E Ω Ω => S.point_derivation_coordinate D P) D ↔ ∀ s a, D (e s a) = 0 := by
  have hw : (fun D : Derivation S.E Ω Ω => S.point_derivation_coordinate D P) = ⇑(intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o ξ) :=
    funext fun D => derivation_coordinate_eq S hP ho D
  rw [hw]
  constructor
  · intro hD s a
    refine intermediate_number_field_condition_3.derivation_basis_entry_eq_zero he hδ hlo_136 D (fun x hx => ?_) s a
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨s', hs'⟩ := hD U
    exact ⟨s', hs'.symm⟩
  · intro hD U
    obtain ⟨s', hs'⟩ := intermediate_number_field_condition_3.deriv_mem_of_basis_constants he hlo_136 D hD (LinearMap.mem_range_self _ U)
    exact ⟨s', hs'.symm⟩

theorem point_derivation_coordinate_condition (hP : P.BaseChangeCompatibility ξ) (ho : S.ω.projective_chart_condition_1 o ξ) (D : Derivation S.E Ω Ω)
    (v : Fin S.ω.g → S.E) (wed_100 : S.point_derivation_coordinate D P = fun a => algebraMap S.E Ω (v a)) :
    derivation_coordinate_condition_1 (fun D : Derivation S.E Ω Ω => S.point_derivation_coordinate D P) D := by
  have hw : (fun D : Derivation S.E Ω Ω => S.point_derivation_coordinate D P) = ⇑(intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o ξ) :=
    funext fun D => derivation_coordinate_eq S hP ho D
  rw [hw, intermediate_number_field_condition_3.derivation_stability_iff S.closed ho]
  intro t
  refine ⟨0, funext fun a => ?_⟩
  rw [← derivation_coordinate_eq S hP ho, wed_100, map_zero]
  simp

theorem derivation_mem_adjoin_3 (D : Derivation S.E Ω Ω)
    (h : ∀ l, D (ξ l) ∈ IntermediateField.adjoin S.E (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin S.E (Set.range ξ)) : D x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end growth_duality_valuation_bound

open growth_duality_valuation_bound in
theorem number_field_valuation_bound_holds : growth_duality_valuation_bound := by
  classical
  intro hCK G G' blo_104 h_arg_3734 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hT
  obtain ⟨_, h_loc_5004, -⟩ := id hS
  have hr : S.r + 1 ≤ g := h_loc_5004.2.2.2.1
  have h_le_6218 : S.ω.g ≤ g := h_loc_5004.2.2.2.2.2.1
  have hL : Pol_100.EquivariantRadialContraction G := h_arg_3734.1
  have hG : Num_100 G := blo_104.1
  have h_le_8207 : Lift G G' := blo_104.lift
  have hfin : ∀ {x : ℕ} (k : ℕ), x = G^[k] g → k ≤ 99 → x ≤ G' g := fun k hx hk => h_le_8207.le hx.le hk
  have height_linear_forms_le : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.add_le_iterate_succ_of_le_iterate_2 1 g).trans (hG.iterate_le_size_add_mul hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.le_iterate_of_growth k g
  obtain ⟨hch, h_loc_10457, -, log_height_le_of_size_bound⟩ := hP
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have h_mem_229 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := is_transcendence_basis_over_rat hT
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := h_mem_229.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have h_mem_2386 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_mem_766 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.add_two_le_majorant_1 g; omega
  obtain ⟨b, hb⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (K := Ω) hT
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ Alg_102 (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine independent_family_field_bound hL hy₁ (g := G g) (height_linear_forms_le 1 le_rfl (by omega)) K0 (fun s => h_mem_766 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (h_mem_766 l) ((log_height_le_of_size_bound l).mono (hG.weight_lt_of_boundary_bound g).le)
    show b t (ξ s) ∈ K0 ∧ Alg_102 (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, alg_of_size_of_idempotent _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, alg_of_size_of_idempotent _ hg3 (mul_zero 0)⟩
  let elliptic_quotient_parameter := intermediate_number_field_condition_3.derivation_coordinates_1 (E := S.E) S.ω o ξ
  have h_loc_21805 : ∀ D, S.point_derivation_coordinate D P = elliptic_quotient_parameter D := derivation_coordinate_eq S h_loc_10457 hch
  have hV₁ : ∀ (t : T) a, S.point_derivation_coordinate (b t) P a ∈ K0 ∧
      Alg_102 (G^[2] (G (G g))) (fun t : T => ξ t) (S.point_derivation_coordinate (b t) P a) := by
    intro t a
    have h := homogeneous_presentation_size_bound hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 h_mem_2386 o ξ
      (fun l => ⟨h_mem_766 l, (log_height_le_of_size_bound l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [h_loc_21805]
    exact h
  have h_loc_23850 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D => derivation_basis_formula hT (fun t => b t) hb D
  have hrange : LinearMap.range elliptic_quotient_parameter = Submodule.span Ω (Set.range fun (t : T) a => S.point_derivation_coordinate (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [h_loc_23850 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_loc_21805]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [h_loc_21805]⟩
  obtain ⟨q, e, σ, he, hδ, commuting_matrix_polynomial_relation⟩ := IntegralExtensions_2.exists_laurent_spanning_family (LinearMap.range elliptic_quotient_parameter)
  obtain ⟨hc, hY⟩ := algebraic_independence_over_subfield hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.point_derivation_coordinate (b t) P a) (height_linear_forms_le 4 (by norm_num) (by omega)) hV₁ e σ
    (fun s => by rw [← hrange]; exact he s) hδ (fun v wed_100 => commuting_matrix_polynomial_relation v (by rw [hrange]; exact wed_100))
  obtain ⟨A, T', h_loc_23567, hcard, hB, halg⟩ :=
    exists_transcendence_basis_exchange (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T h_mem_229
  let a := A.card
  let h_loc_6320 : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen h_loc_6320 = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range h_loc_6320) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have h_loc_1699 : ∀ s a', IsAlgebraic (gen h_loc_6320) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have h_loc_5765 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (h_loc_6320 i) = 0) → ∀ s a', D (e s a') = 0 := by
    intro D hD s a'
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D.restrictScalars ℚ) (S := Set.range h_loc_6320)
      (by rintro _ ⟨i, rfl⟩; exact hD i) (h_loc_1699 s a')
  have h_loc_21743 : ∀ D : Derivation S.E Ω Ω,
      derivation_coordinate_condition_1 (fun D : Derivation S.E Ω Ω => S.point_derivation_coordinate D P) D ↔ ∀ i, D (h_loc_6320 i) = 0 := by
    intro D
    rw [chart_derivation_coordinates S h_loc_10457 hch e σ he hδ commuting_matrix_polynomial_relation D]
    exact ⟨fun h i => h _ _, h_loc_5765 D⟩
  have h_loc_25211 : ∀ x : S.E, algebraMap S.E Ω x ∈ (algebraicClosure (gen h_loc_6320) Ω).toSubfield := by
    intro x
    show algebraMap S.E Ω x ∈ algebraicClosure (gen h_loc_6320) Ω
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.tower_top (gen h_loc_6320) (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic x))
  let C : IntermediateField S.E Ω := (algebraicClosure (gen h_loc_6320) Ω).toSubfield.toIntermediateField h_loc_25211
  have h_loc_10218 : ∀ x, x ∈ C ↔ IsAlgebraic (gen h_loc_6320) x := fun x => mem_algebraicClosure_iff
  let u : Fin a → C := fun i => ⟨h_loc_6320 i, (h_loc_10218 _).2 (isAlgebraic_algebraMap
    (⟨h_loc_6320 i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen h_loc_6320))⟩
  have hB' : IsTranscendenceBasis ℚ (Sum.elim h_loc_6320 fun t : T' => ξ t) := by
    have := hB.comp_equiv (Equiv.sumCongr A.equivFin.symm (Equiv.refl T'))
    convert this using 1
    funext x
    cases x <;> rfl
  let y₂ : Fin a ⊕ T' → Ω := Sum.elim h_loc_6320 fun t : T' => ξ t
  have hy₂ : AlgebraicIndependent ℚ y₂ := hB'.1
  have h_loc_21551 : a + Fintype.card T' = Fintype.card T := by simpa [Fintype.card_coe] using hcard
  have h_le_8364 : Fintype.card (Fin a ⊕ T') ≤ S.r + 1 := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have h_loc_16103 : ∀ l, Alg_102 (G (G^[7] g)) y₂ (ξ l) := by
    intro l
    refine (hL.2.2.1 : Pol_100.pol_104 G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin a ⊕ T')) (fun o => o.elim (ξ l) y₂) ⟨height_linear_forms_le 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]
      exact height_linear_forms_le 7 (by norm_num) (by omega)
    · rintro (_ | i | t)
      · exact (log_height_le_of_size_bound l).mono (hgk 7)
      · exact (hY _ _).2
      · exact (log_height_le_of_size_bound t).mono (hgk 7)
    · intro h
      haveI := hB'.isAlgebraic
      exact ((hy₂.option_iff_transcendental (ξ l)).1 h) (Algebra.IsAlgebraic.isAlgebraic (ξ l))
  obtain ⟨β, hβ⟩ := IntegralExtensions_2.exists_coordinate_derivation_basis_1 (E := ℚ) (K := Ω) hB'
  have h_loc_3863 : ∀ j (c : S.E), β j (algebraMap S.E Ω c) = 0 := fun j c =>
    IntegralExtensions_2.derivation_zero_of_algebraic_3 (β j)
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
  choose b₂ hb₂ using fun j => IntegralExtensions_2.specialization_comparison (E := ℚ) (C := S.E) (K := Ω) (β j) (h_loc_3863 j)
  have h_loc_9321 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (h_loc_6320 i) = 0) → D = ∑ t : T', D (ξ t) • b₂ (Sum.inr t) := by
    intro D hD
    have h := derivation_basis_formula hB' (fun j => β j) hβ (D.restrictScalars ℚ)
    ext x
    have hx : D x = ∑ j, D (y₂ j) * β j x := by
      have := congrArg (fun D' : Derivation ℚ Ω Ω => D' x) h
      simpa only [finite_derivation_apply, Derivation.smul_apply, smul_eq_mul, Derivation.coe_restrictScalars]
        using this
    rw [Fintype.sum_sum_type] at hx
    simp only [y₂, Sum.elim_inl, Sum.elim_inr, hD, zero_mul, Finset.sum_const_zero, zero_add] at hx
    rw [finite_derivation_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, hb₂]
    exact hx
  have h_loc_16864 : ∀ j j', b₂ j (y₂ j') = if j = j' then 1 else 0 := fun j j' => (hb₂ j _).trans (hβ j j')
  have h_mem_979 : ∀ j, y₂ j ∈ K0 := by
    rintro (i | t)
    · exact (hY _ _).1
    · exact h_mem_766 _
  let n₂ := G (G^[7] g)
  have h_le_1651 : g ≤ n₂ := hgk 8
  have h_le_8468 : 3 ≤ n₂ := hg3.trans (hG.iterate_le_size_add_mul (i := 1) (j := 8) (by norm_num) le_rfl)
  have hd₂ : ∀ (t : T') l, b₂ (Sum.inr t) (ξ l) ∈ K0 ∧ Alg_102 (G n₂) y₂ (b₂ (Sum.inr t) (ξ l)) := by
    intro t l
    rw [hb₂]
    refine independent_family_field_bound hL hy₂ (g := n₂) (h_le_8364.trans (by omega)) K0 h_mem_979 (β (Sum.inr t))
      (fun j => ?_) (h_mem_766 l) (h_loc_16103 l)
    rw [hβ]
    split_ifs
    · exact ⟨one_mem _, alg_of_size_of_idempotent _ h_le_8468 (mul_one 1)⟩
    · exact ⟨zero_mem _, alg_of_size_of_idempotent _ h_le_8468 (mul_zero 0)⟩
  have h_le_8506 : Fintype.card T' ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin] at h_le_8364
    omega
  have hV₂ : ∀ (t : T') a, S.point_derivation_coordinate (b₂ (Sum.inr t)) P a ∈ K0 ∧
      Alg_102 (G^[2] (G n₂)) y₂ (S.point_derivation_coordinate (b₂ (Sum.inr t)) P a) := by
    intro t a
    have h := homogeneous_presentation_size_bound hL hG S hS hy₂ (m := G n₂) (h_le_1651.trans (hG.weight_lt_of_boundary_bound _).le) K0 h_mem_2386 o ξ
      (fun l => ⟨h_mem_766 l, (h_loc_16103 l).mono (hG.weight_lt_of_boundary_bound _).le⟩) (b₂ (Sum.inr t)) (hd₂ t) a
    rw [h_loc_21805]
    exact h
  let K' := IntermediateField.adjoin S.E (Set.range ξ)
  have h_mem_1365 : ∀ x ∈ K0, x ∈ K' := fun x hx => generated_coordinate_membership S θ ξ hx
  have hpres : ∀ D : Derivation S.E Ω Ω, (∀ l, D (ξ l) ∈ K0) → ∀ x ∈ K', D x ∈ K' :=
    fun D h x hx => derivation_mem_adjoin_3 S D (fun l => h_mem_1365 _ (h l)) hx
  obtain ⟨matrix_coordinate_polynomial_of_nondegenerate, f, hfv, h_loc_2246⟩ := chart_base_change_compatibility hCK S hch h_loc_10457 e σ (fun s => by
      obtain ⟨c, h_le_8713, hce⟩ := hc s
      refine ⟨∑ t, c t • b t, hpres _ (fun l => ?_), ?_⟩
      · rw [finite_derivation_apply]
        simp only [Derivation.smul_apply, smul_eq_mul]
        exact sum_mem fun t _ => mul_mem (h_le_8713 t) (hd t l).1
      · rw [h_loc_21805, map_sum, hce]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]
        congr 1
        funext a'
        simp only [h_loc_21805])
    (fun D => by rw [h_loc_21805]; exact commuting_matrix_polynomial_relation _ (LinearMap.mem_range_self _ _))
  have h_loc_11232 : ∀ (t : T') i, b₂ (Sum.inr t) (h_loc_6320 i) = 0 := by
    intro t i
    have := h_loc_16864 (Sum.inr t) (Sum.inl i)
    simpa [y₂] using this
  have h_loc_22818 : ∀ t : T', S.point_derivation_coordinate (b₂ (Sum.inr t)) P ∈
      Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) :=
    fun t => h_loc_2246 _ (hpres _ fun l => (hd₂ t l).1) (h_loc_5765 _ (h_loc_11232 t))
  let complex_coordinate_condition : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D : Derivation S.E Ω Ω, S.point_derivation_coordinate D P = fun a => algebraMap S.E Ω (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [h_loc_21805, map_add, ← h_loc_21805, ← h_loc_21805, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by rw [h_loc_21805, map_zero]; funext a; simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E Ω c • D, ?_⟩
        rw [h_loc_21805, map_smul, ← h_loc_21805, hD]
        funext a
        simp [Algebra.smul_def] }
  obtain ⟨q', e', σ', h_arg_4216, prime_measure_eq_3, h_loc_15016⟩ := IntegralExtensions_2.exists_laurent_spanning_family complex_coordinate_condition
  have hconst : ∀ (D : Derivation S.E Ω Ω) (v : Fin S.ω.g → S.E),
      S.point_derivation_coordinate D P = (fun a => algebraMap S.E Ω (v a)) → ∀ i, D (h_loc_6320 i) = 0 :=
    fun D v wed_100 => (h_loc_21743 D).1 (point_derivation_coordinate_condition S h_loc_10457 hch D v wed_100)
  have h_loc_6003 : ∀ s, (fun a => algebraMap S.E Ω (e' s a)) ∈
      Submodule.span Ω (Set.range fun (t : T') a => S.point_derivation_coordinate (b₂ (Sum.inr t)) P a) := by
    intro s
    obtain ⟨D, hD⟩ := h_arg_4216 s
    rw [← hD, h_loc_9321 D (hconst D _ hD), h_loc_21805, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_loc_21805]⟩)
  have h_loc_15609 : ∀ s s', (fun a => algebraMap S.E Ω (e' s a)) (σ' s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [prime_measure_eq_3]
    split_ifs <;> simp
  have hlo_102 : ∀ v ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) :=
    fun v wed_100 => span_coordinate_expansion f e' σ' (fun j => h_loc_15016 (f j) (hfv j)) wed_100
  have h_mem_177 : ∀ v ∈ Submodule.span Ω (Set.range fun (t : T') a => S.point_derivation_coordinate (b₂ (Sum.inr t)) P a),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) := fun v wed_100 =>
    hlo_102 v (Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact h_loc_22818 t) wed_100)
  obtain ⟨-, hle_121⟩ := algebraic_independence_over_subfield hL hG hy₂ (m := G^[2] (G n₂)) K0
    (fun (t : T') a => S.point_derivation_coordinate (b₂ (Sum.inr t)) P a) (h_le_8506.trans (hgk 11)) hV₂
    (fun s a => algebraMap S.E Ω (e' s a)) σ' h_loc_6003 h_loc_15609 h_mem_177
  have h_inj_80 : Function.Injective σ' := by
    intro s s' h
    by_contra eva_108
    have := prime_measure_eq_3 s s'
    rw [← h, prime_measure_eq_3 s s, if_pos rfl, if_neg eva_108] at this
    exact one_ne_zero this
  have hq' : q' ≤ S.ω.g := by simpa using Fintype.card_le_of_injective σ' h_inj_80
  let m₃ := G^[3] (G^[2] (G n₂))
  have h_le_1173 : g + 14 ≤ m₃ := hG.add_le_iterate_succ_of_le_iterate_2 14 g
  let h_loc_20874 : Fin S.ω.g → Fin S.ω.g → MvPolynomial (Fin q' × Fin S.ω.g) ℤ := fun i c =>
    MvPolynomial.C (if c = i then 1 else 0) - ∑ s, if c = σ' s then X (s, i) else 0
  have h_loc_8786 : ∀ i c, Bounded_1 m₃ (h_loc_20874 i c) := by
    intro i c
    have h1 := Bounded_1.pol_100 Finset.univ
      (fun s => if c = σ' s then (X (s, i) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) else 0) (g := 1)
      (fun s _ => by split_ifs; exacts [degree_coeff_bound_variable _, bounded_zero_1 1])
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h0 : Bounded_1 (1 + q') (MvPolynomial.C (if c = i then (1 : ℤ) else 0) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) :=
      bounded_int_const _ (by split_ifs <;> simp [Nat.one_le_two_pow])
    exact (h0.fg_adjoin_and_is_transcendence_basis h1).mono (by omega)
  have h_loc_21343 : ∀ i c, algebraMap S.E Ω (selected_coordinate e' σ' i c) =
      aeval (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2)) (h_loc_20874 i c) := by
    intro i c
    simp [h_loc_20874, selected_coordinate, apply_ite, mul_ite]
  have h_mem_191 : ∀ i c, algebraMap S.E Ω (selected_coordinate e' σ' i c) ∈ K0 := by
    intro i c
    rw [h_loc_21343]
    exact aeval_int_mem_intermediate_field K0 (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2))
      (fun p => (hle_121 p.1 p.2).1) (h_loc_20874 i c)
  have h_loc_13841 : ∀ i c, Alg_102 (G m₃) y₂ (algebraMap S.E Ω (selected_coordinate e' σ' i c)) := by
    intro i c
    refine ((hL.2.1 : Pol_100.is_adapted_family G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } m₃
      (Fin q' × Fin S.ω.g)).1 (fun p => algebraMap S.E Ω (e' p.1 p.2)) (algebraMap S.E Ω (selected_coordinate e' σ' i c))
      (fun p => (hle_121 p.1 p.2).2)
      ⟨h_loc_20874 i c, 1, h_loc_8786 i c, bounded_of_variable_or_constant _, by simp, by rw [map_one, one_mul, h_loc_21343]⟩
  have hW : ∀ {τ : Type} [Fintype τ] (y : τ → Ω) (m : ℕ), g ≤ m → (∀ l, Alg_102 m y (ξ l)) → ∀ j, Alg_102 m y (W j) := by
    intro τ _ y m hm hξ j
    rcases j with _ | l
    · exact (SmoothHomogeneousPresentation.alg_of_size_chart_scalar S hS y).mono hm
    · exact hξ l
  have h_le_5489 : Fintype.card (Option (Fin (S.r + 1))) ≤ g + 1 := by simp; omega
  have hquot : ∀ i, Quo_100 (G (G^[7] g)) W (h_loc_6320 i) := fun i =>
    (hL.2.2.2.2.1 : Pol_100.Quot G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin (S.r + 1))) W (h_loc_6320 i)
      ⟨height_linear_forms_le 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), height_linear_forms_le 7 (by norm_num) h_le_5489,
        hW _ _ (hgk 7) fun l => (log_height_le_of_size_bound l).mono (hgk 7)⟩ (hY _ _).2 (hY _ _).1
  have h_le_4304 : Fintype.card (Fin a ⊕ T') ≤ G m₃ := by
    have : Fintype.card (Fin a ⊕ T') ≤ g := by omega
    exact this.trans (hgk 15)
  have h_loc_16384 : ∀ i c, Exceptional_1 (G (G m₃)) (fun _ : Unit => selected_coordinate e' σ' i c) := by
    intro i c
    obtain ⟨H, hH, h_loc_24104, h_loc_9833⟩ := (hL.2.2.1 : Pol_100.pol_104 G)
      { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃) Unit
      (fun _ => algebraMap S.E Ω (selected_coordinate e' σ' i c))
      ⟨h_le_4304, by simp; exact (hgk 15).trans' (by omega), fun _ => h_loc_13841 i c⟩
      (fun h => (algebraicIndependent_unique_type_iff.1 h)
        (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω)
          (Algebra.IsAlgebraic.isAlgebraic (selected_coordinate e' σ' i c))))
    refine ⟨H, hH, h_loc_24104, (algebraMap S.E Ω).injective ?_⟩
    rw [map_zero, ← h_loc_9833, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have h_loc_9586 : ∀ i c, Quo_100 (G (G m₃)) W (algebraMap S.E Ω (selected_coordinate e' σ' i c)) := fun i c =>
    (hL.2.2.2.2.1 : Pol_100.Quot G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃)
      (Option (Fin (S.r + 1))) W _
      ⟨h_le_4304, h_le_5489.trans (((by omega : g + 1 ≤ g + 14).trans h_le_1173).trans (hG.weight_lt_of_boundary_bound _).le), hW _ _ (hgk 15)
        fun l => (h_loc_16103 l).mono (hG.iterate_le_size_add_mul (i := 8) (j := 15) (by norm_num) le_rfl)⟩
      (h_loc_13841 i c) (h_mem_191 i c)
  have hlo_149 : G (G^[7] g) ≤ G' g := hfin 8 rfl (by norm_num)
  have h_le_3457 : G (G m₃) ≤ G' g := hfin 16 rfl (by norm_num)
  have h_loc_16043 : a + S.ω.g + S.r + 1 ≤ G' g := by
    have ha : a ≤ g := by omega
    have h1 : a + S.ω.g ≤ G^[1] g := hG.lev_100 (i := 0) ha h_le_6218
    have h2 : (a + S.ω.g) + (S.r + 1) ≤ G^[2] g := hG.lev_100 (i := 1) h1 ((hr.trans (hgk 1)))
    have := hfin 2 rfl (by norm_num) |>.trans' h2
    omega
  refine ⟨C, ⟨SmoothHomogeneousPresentation.FieldPointCoordinateData.mk a u T' S.ω.g (selected_coordinate e' σ') hch h_loc_10457 h_loc_16043 hB' ?_
    (fun l => (h_loc_16103 l).mono hlo_149) (fun i => (hquot i).mono hlo_149)
    (fun i b => ⟨(h_loc_16384 i b).mono h_le_3457, (h_loc_9586 i b).mono h_le_3457⟩) h_loc_21743 ?_ ?_⟩⟩
  · intro x
    constructor
    · rintro ⟨c, rfl⟩
      exact (h_loc_10218 _).1 c.2
    · intro hx
      exact ⟨⟨x, (h_loc_10218 x).2 hx⟩, rfl⟩
  · intro D
    constructor
    · intro hD i
      have h1 : S.point_derivation_coordinate D P ∈
          Submodule.span Ω (Set.range fun (t : T') a => S.point_derivation_coordinate (b₂ (Sum.inr t)) P a) := by
        rw [h_loc_9321 D hD, h_loc_21805, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [h_loc_21805]⟩)
      have h2 : S.point_derivation_coordinate D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (e' j a)) := by
        rw [h_mem_177 _ h1]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      exact (equations_iff_mem_span e' σ' prime_measure_eq_3 Ω _).2 h2 i
    · intro h
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1
        ((equations_iff_mem_span e' σ' prime_measure_eq_3 Ω (S.point_derivation_coordinate D P)).1 h)
      choose LieDirectSumDecomposition hDs using fun s => (h_arg_4216 s : ∃ D : Derivation S.E Ω Ω, _)
      have h0 : elliptic_quotient_parameter (D - ∑ s, c s • LieDirectSumDecomposition s) = 0 := by
        have h1 : elliptic_quotient_parameter D = ∑ s, c s • elliptic_quotient_parameter (LieDirectSumDecomposition s) := by
          rw [← h_loc_21805 D, ← hc']
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← h_loc_21805 (LieDirectSumDecomposition s), hDs s]
        rw [map_sub, map_sum, h1]
        simp only [map_smul, sub_self]
      have h_loc_23187 : S.point_derivation_coordinate (D - ∑ s, c s • LieDirectSumDecomposition s) P = fun a => algebraMap S.E Ω ((0 : Fin S.ω.g → S.E) a) := by
        rw [h_loc_21805, h0]
        funext a
        simp
      intro i
      have hi := hconst _ _ h_loc_23187 i
      rw [Derivation.sub_apply, finite_derivation_apply] at hi
      simp only [Derivation.smul_apply, smul_eq_mul, fun s => hconst _ _ (hDs s) i, mul_zero,
        Finset.sum_const_zero, sub_zero] at hi
      exact hi
  · intro v
    have h1 := equations_iff_mem_span e' σ' prime_measure_eq_3 S.E v
    simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1]
    constructor
    · intro wed_100
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact h_arg_4216 s) : Submodule.span S.E (Set.range e') ≤ complex_coordinate_condition) wed_100
    · intro wed_100
      rw [h_loc_15016 v wed_100]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end Corollaries_1.LogCotangent_1
