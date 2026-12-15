import P.IterateUpperBound_M49271
import P.NumberFieldExtensionConditionProved_M37512
import P.AevalMatrixDet_M62920
import P.EffectiveFormBoundMono_M23526
import P.EffectiveFormBoundMono_M89437
import P.AlgOfSizeMono_M62263
import P.ValEqHomOfMem_M96831
import P.ExistsAlgebraicallyClosedLift_M24542

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open NumberField Height MvPolynomial Module w_arith.V
open AbcStatement_1 (ht)
open w_arith.V.EffectiveForm_1 (Num_100 Lift Bounded_1 Exceptional_1 Alg_102 Specialises_1 Tangent_1 coordinate_minor RationalShadowApproximation effective_growth_condition_2 FinitelyIndexedField)
open w_arith.V.EffectiveForm_1.Field (Sized_1 subgroup_growth_condition)
open w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.SiegelGeneratorStep (number_field_extension_condition_proved number_field_embedding_condition_holds_2 finite_field_theorem finite_family_theorem_1 polynomial_operator_theorem number_field_descent_condition_holds
  number_field_base_change_condition_holds)
open Fintype (card)

private theorem polynomial_bounded_mono_2 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) (hg : g ≤ g') :
    Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem alg_of_size_mono_1 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, polynomial_bounded_mono_2 hb hg, hx⟩

private theorem growth_iterate_bounds {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : Exceptional_1 e t)
    (he : e ≤ e') : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, polynomial_bounded_mono_2 hb he, hz⟩

private theorem bounded_field_coordinates_mono {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : bounded_field_coordinates e r t) (he : e ≤ e') : bounded_field_coordinates e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

private theorem sized_mono_1 {g g' : ℕ} {X : FieldWithFinitelyGeneratedSubfield} {τ γ μ : Type} [Fintype τ] [Fintype γ] [Fintype μ] {y : τ → X.K}
    {c : γ → X.K} {w : μ → X.K} (h : Sized_1 g X y c w) (hg : g ≤ g') : Sized_1 g' X y c w :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_of_size_mono_1 (h.size.1 j) hg,
    fun l => alg_of_size_mono_1 (h.size.2.1 l) hg, fun i => alg_of_size_mono_1 (h.size.2.2 i) hg⟩

private theorem valuation_add_sq_le {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b * b + 2 * b ≤ G b := by
  calc b * b + 2 * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem le_iterate_of_growth {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((by omega : G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (valuation_add_sq_le hG _))

private theorem iterate_le_size_add_mul {G : ℕ → ℕ} (hG : Num_100 G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (le_iterate_of_growth hG k b'))

private theorem iterate_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (iterate_le_size_add_mul hL.1 hi le_rfl).trans (hL.2 b)

private theorem scaled_error_le_of_pow_le {G : ℕ → ℕ} (hG : Num_100 G) (k b : ℕ) : 2 * G^[k] b ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (by omega : 2 * G^[k] b ≤ G^[k] b * G^[k] b + 2 * G^[k] b).trans (valuation_add_sq_le hG _)

private theorem card_add_le_growth {G : ℕ → ℕ} (hG : Num_100 G) {g : ℕ} {σ ν : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ν] (B : Type) [Fintype B] (hB : card B ≤ card (σ → σ ⊕ ν)) (hg : card (σ ⊕ ν) ≤ g) :
    card σ + card B ≤ G g := by
  have hs : card σ ≤ g := by rw [Fintype.card_sum] at hg; omega
  have hP : card B ≤ (g + 2) ^ g := by
    refine hB.trans ?_
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hs)
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  calc card σ + card B ≤ g + (g + 2) ^ g := by omega
    _ ≤ (g + 2) ^ g * (g + 2) ^ 2 := by
      have h2 : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
      rw [h2]
      nlinarith [Nat.mul_le_mul_right g h1]
    _ = (g + 2) ^ (g + 2) := (pow_add _ _ _).symm
    _ ≤ G g := hG.2 g

private theorem val_eq_hom_of_mem {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a : K} (h : a ∈ z.A) :
    z.val a = z.φ ⟨a, h⟩ := by
  simp [FieldValuedPoint.val, h]

private theorem coordinate_ne_zero_of_minor {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] {x : ι → F}
    {v : σ → ι → F} {I : σ → ι} (h : coordinate_minor x v I ≠ 0) (t : σ) : x (I t) ≠ 0 := by
  intro h0
  exact h (Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [h0])

private theorem specialization_of_unit_coordinates {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : FieldValuedPoint K F)
    {x' : ι → K} {v' : σ → ι → K} {x : ι → F} {v : σ → ι → F} {I : σ → ι}
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (wed_100 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l)
    (hinv : ∀ t, (x' (I t))⁻¹ ∈ z.A) (eva_108 : coordinate_minor x v I ≠ 0) :
    coordinate_minor x' v' I ≠ 0 ∧ z.val (coordinate_minor x' v' I) = coordinate_minor x v I := by
  let M : Matrix σ σ z.A := Matrix.of fun s t => ⟨v' s (I t) * (x' (I t))⁻¹, z.A.mul_mem (wed_100 s (I t)).1 (hinv t)⟩
  have dif_105 : coordinate_minor x' v' I = (M.det : K) := by
    rw [← z.A.subtype_apply, RingHom.map_det]
    unfold coordinate_minor
    congr 1
    ext s t
    simp [M, div_eq_mul_inv]
  have h_loc_15461 : ∀ t, z.φ ⟨(x' (I t))⁻¹, hinv t⟩ = (x (I t))⁻¹ := by
    intro t
    have h0 : x' (I t) ≠ 0 := by
      intro h0
      have := (hx (I t)).2
      rw [h0, val_eq_hom_of_mem z z.A.zero_mem] at this
      exact coordinate_ne_zero_of_minor eva_108 t (by rw [← this]; exact map_zero z.φ)
    apply eq_inv_of_mul_eq_one_right
    rw [← (hx (I t)).2, val_eq_hom_of_mem z (hx (I t)).1, ← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have com_102 : z.val (coordinate_minor x' v' I) = coordinate_minor x v I := by
    rw [dif_105, val_eq_hom_of_mem z M.det.2, RingHom.map_det]
    unfold coordinate_minor
    congr 1
    ext s t
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, M]
    rw [show (⟨v' s (I t) * (x' (I t))⁻¹, _⟩ : z.A) = ⟨v' s (I t), (wed_100 s (I t)).1⟩ * ⟨(x' (I t))⁻¹, hinv t⟩ from rfl,
      map_mul, h_loc_15461, ← val_eq_hom_of_mem z (wed_100 s (I t)).1, (wed_100 s (I t)).2, div_eq_mul_inv]
  refine ⟨fun h0 => eva_108 ?_, com_102⟩
  rw [← com_102, h0, val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

private theorem place_weight_reindex {F B B' ι ι' : Type} [Field F] [NumberField F] {j : B → F} {u : B → ι → F}
    {a : InfinitePlace F → B} {b : FinitePlace F → B} {j' : B' → F} {u' : B' → ι' → F} {a' : InfinitePlace F → B'}
    {b' : FinitePlace F → B'} (ha : ∀ w, j (a w) = j' (a' w)) (hb : ∀ w, j (b w) = j' (b' w))
    (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    adelic_height j u a b = adelic_height j' u' a' b' := by
  unfold adelic_height
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha]
  · refine finsum_congr fun w => ?_
    rw [hb]
    congr 1
    classical
    exact if_congr (hu w) rfl rfl

private theorem bounded_coordinates_of_comp {α β F : Type} [Field F] [NumberField F] {e : ℕ} {r : ℝ} (E : α ≃ β)
    {t : β → F} (h : bounded_field_coordinates e r (t ∘ E)) : bounded_field_coordinates e r t := by
  obtain ⟨H, hH, exists_weighted_homogeneous_monic_relation, h_loc_19600, exi_115⟩ := h
  refine ⟨rename E H, ?_, (totalDegree_rename_le _ _).trans exists_weighted_homogeneous_monic_relation, fun d => ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ E.injective (h0.trans (map_zero _).symm))
  · have hd : (d.mapDomain E.symm).mapDomain E = d := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [← hd, coeff_rename_mapDomain _ E.injective]
    exact h_loc_19600 _
  · rw [eval_rename]
    exact exi_115

private theorem ht_nonneg_of_number_field {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)


private theorem specializes_right {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : Specialises_1 (Sum.elim c' x') (Sum.elim c x)) : Specialises_1 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

private theorem effective_approximation_of_vojta (h_mem_1944 : dedekind_factorial_bound_context_condition) (G : ℕ → ℕ) (hG : Num_100 G) (hL : EffectiveForm_1.Pol_100.EquivariantRadialContraction G)
    (hSR : number_field_extension_condition_74 G) (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    (S : RationalShadowApproximation σ) (X : FieldWithFinitelyGeneratedSubfield) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (ConstantSectionPresentation : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (aev_100 : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ) (hcard : card (σ ⊕ ν) ≤ g) (hT : ∀ i, X.T i = x' (.inl (ConstantSectionPresentation i)))
    (hS : Sized_1 (G g) X (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) c' x')
    (wed_100 : ∀ s l, Alg_102 (G^[5] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) (v' s l))
    (blo_104 : ∀ I, Alg_102 (G^[5] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) (coordinate_minor x' v' I))
    (hfg : (⊤ : IntermediateField ℚ K₀).FG) (hx₀ : ι ∘ x₀ = x')
    (hfr : ∀ I : σ → σ ⊕ ν, ι (der_108 aev_100 (x₀ ∘ I ∘ e)) = coordinate_minor x' v' I) :
    ∃ 𝒢 : Finset X.K, subgroup_growth_condition (G^[30] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r →
        ∀ (z : FieldValuedPoint X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → EffectiveForm_1.coset_condition_genus g x v → recursive_complexity_bound (G^[60] g') F ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          bounded_field_coordinates (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i) := by
  classical
  have h_lt_190 : G g ≤ G^[5] g := by simpa using iterate_le_size_add_mul hG (show 1 ≤ 5 by norm_num) (le_refl g)
  have hx' : ∀ l, x' l = ι (x₀ l) := fun l => (congrFun hx₀ l).symm
  let B := {I : σ → σ ⊕ ν // coordinate_minor x' v' I ≠ 0}
  let u : B → Fin (card σ) → K₀ := fun I => x₀ ∘ I.1 ∘ e
  have h_loc_16136 : ∀ a i, ι (u a i) = x' (a.1 (e i)) := fun a i => (hx' _).symm
  have h_loc_22961 : ∀ a, ι (der_108 aev_100 (u a)) = coordinate_minor x' v' a.1 := fun a => hfr a.1
  have hT₀ : X.T = ι ∘ fun i => x₀ (.inl (ConstantSectionPresentation i)) := funext fun i => by simp [hT, hx']
  have hnB : card σ + card B ≤ G^[5] g :=
    (card_add_le_growth hG B (Fintype.card_subtype_le _) hcard).trans h_lt_190
  obtain ⟨h_loc_21800, h_arg_399, hrel⟩ := hSR (G^[5] g) X (S.U ⊕ S.T) S.γ (σ ⊕ ν) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) c' x'
    (sized_mono_1 hS h_lt_190) K₀ hfg ι (card σ) aev_100 (fun i => x₀ (.inl (ConstantSectionPresentation i))) hT₀ B u hnB
    (fun a i => by rw [h_loc_16136]; exact alg_of_size_mono_1 (hS.size.2.1 _) h_lt_190)
    (fun a => ⟨fun h0 => a.2 (by rw [← h_loc_22961, h0, map_zero]), by rw [h_loc_22961]; exact blo_104 a.1⟩)
  let E : FinitelyIndexedField := { K := X.K, τ := S.U ⊕ S.T, y := S.exists_embedding_transcendental_image c' (x' ∘ .inl), indep := hS.indep }
  have h_loc_17498 : ∀ l, Alg_102 (G^[6] g) (S.exists_embedding_transcendental_image c' (x' ∘ .inl)) (x' l)⁻¹ := by
    intro l
    have h := (hL.1 E (G g) (x' l) (x' l) (hS.size.2.1 l) (hS.size.2.1 l)).2.2.2.1
    exact alg_of_size_mono_1 h (by simpa using iterate_le_size_add_mul hG (show 2 ≤ 6 by norm_num) (le_refl g))
  refine ⟨h_loc_21800 ∪ (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2) ∪ Finset.univ.image fun l => (x' l)⁻¹,
    ⟨?_, ?_⟩, fun s l => ?_, ?_⟩
  · have hs : card σ ≤ g := by rw [Fintype.card_sum] at hcard; omega
    have h1 := Finset.card_union_le (h_loc_21800 ∪ Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
      (Finset.univ.image fun l => (x' l)⁻¹)
    have h2 := Finset.card_union_le h_loc_21800 (Finset.univ.image fun p : σ × (σ ⊕ ν) => v' p.1 p.2)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (σ × (σ ⊕ ν)))) (f := fun p => v' p.1 p.2)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (σ ⊕ ν))) (f := fun l => (x' l)⁻¹)
    rw [Finset.card_univ, Fintype.card_prod] at h3
    rw [Finset.card_univ] at h4
    have h5 : card σ * card (σ ⊕ ν) + card (σ ⊕ ν) ≤ g * g + 2 * g :=
      by nlinarith [Nat.mul_le_mul hs hcard]
    have abv_100 : g * g + 2 * g ≤ G^[6] g :=
      (valuation_add_sq_le hG g).trans (by  simpa using iterate_le_size_add_mul hG (show 1 ≤ 6 by norm_num) (le_refl g))
    have h7 : h_loc_21800.card ≤ G^[6] g := by
      have := h_arg_399.1
      rwa [← Function.iterate_succ_apply' G 5] at this
    have h_loc_9582 : 2 * G^[6] g ≤ G^[7] g := scaled_error_le_of_pow_le hG 6 g
    have h_loc_102 : G^[7] g ≤ G^[30] g := iterate_le_size_add_mul hG (by norm_num) le_rfl
    omega
  · intro f hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (hf | ⟨p, rfl⟩) | ⟨l, rfl⟩
    · have := h_arg_399.2 f hf
      rw [← Function.iterate_succ_apply' G 5] at this
      exact alg_of_size_mono_1 this (iterate_le_size_add_mul hG (by norm_num) le_rfl)
    · exact alg_of_size_mono_1 (wed_100 p.1 p.2) (iterate_le_size_add_mul hG (by norm_num) le_rfl)
    · exact alg_of_size_mono_1 (h_loc_17498 l) (iterate_le_size_add_mul hG (by norm_num) le_rfl)
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))
  intro F _ _ g' r hg' hr z x v c h𝒢 hx hc h_loc_23247 h_ne_5 hdisc hcj
  obtain ⟨a₀, b₀, ha₀, hb₀, hlt⟩ := h_ne_5
  have h_mem_960 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l := fun s l =>
    ⟨h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨(s, l), Finset.mem_univ _, rfl⟩))),
      h_loc_23247 s l⟩
  have hinv : ∀ l, (x' l)⁻¹ ∈ z.A := fun l =>
    h𝒢 _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  have key : ∀ I, coordinate_minor x v I ≠ 0 → coordinate_minor x' v' I ≠ 0 ∧ z.val (coordinate_minor x' v' I) = coordinate_minor x v I :=
    fun I hI => specialization_of_unit_coordinates z hx h_mem_960 (fun t => hinv _) hI
  let a : InfinitePlace F → B := fun w => ⟨a₀ w, (key _ (ha₀ w)).1⟩
  let b : FinitePlace F → B := fun w => ⟨b₀ w, (key _ (hb₀ w)).1⟩
  set J := ∑ l, ht (x l) with h_loc_2352
  have pairing_sub_left : adelic_height (fun β => z.val (ι (der_108 aev_100 (u β)))) (fun β i => z.val (ι (u β i))) a b =
      adelic_height (coordinate_minor x v) (fun I s => x (I s)) a₀ b₀ := by
    refine place_weight_reindex (fun w => ?_) (fun w => ?_) (fun w => ?_)
    · rw [h_loc_22961]; exact (key _ (ha₀ w)).2
    · rw [h_loc_22961]; exact (key _ (hb₀ w)).2
    · simp only [h_loc_16136, (hx _).2]
      exact ⟨fun ⟨i, h⟩ => ⟨e i, h⟩, fun ⟨s, h⟩ => ⟨e.symm s, by simpa using h⟩⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hL₁ : (finrank ℚ F : ℝ) * J = ∑ l, logHeight₁ (x l) := by
    rw [h_loc_2352, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by unfold ht; field_simp
  have h_le_1662 : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have h_loc_5091 : (g : ℝ) ≤ G^[5] g := by exact_mod_cast le_iterate_of_growth hG 5 g
  have hineq : ∀ fs : ℝ, (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < fs →
      (finrank ℚ F : ℝ) * J ≤ ((G^[5] g : ℕ) + 1 : ℝ) * fs := by
    intro fs h_loc_549
    have hg1 : (0 : ℝ) < g + 1 := by positivity
    have hpos : 0 < fs := lt_of_le_of_lt (by positivity) h_loc_549
    rw [hL₁]
    have : ∑ l, logHeight₁ (x l) < (g + 1) * fs := by
      rw [one_div, inv_mul_lt_iff₀ hg1] at h_loc_549
      exact h_loc_549
    nlinarith
  have h_loc_933 : 0 ≤ J := Finset.sum_nonneg fun l _ => ht_nonneg_of_number_field _
  have h_loc_24420 : 0 < r := by
    by_contra h
    replace h := not_lt.mp h
    have : (g' : ℝ) * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_loc_23637 : (G (G^[6] g') : ℝ) ≤ G^[60] g' := by
    rw [← Function.iterate_succ_apply' G 6]
    exact_mod_cast iterate_le_size_add_mul hG (by norm_num) le_rfl
  have h_loc_22248 := hrel F (G^[6] g') r ?_ ?_ z J (fun f hf => h𝒢 f (Finset.mem_union_left _ (Finset.mem_union_left _ hf)))
    (((h_mem_1944 F).2.1 _ _ (by exact_mod_cast h_loc_23637)).trans hdisc)
    (fun j => by rw [(hc j).2]; exact (mul_le_mul_of_nonneg_right h_loc_23637 (ht_nonneg_of_number_field _)).trans (hcj j))
    (fun l => by rw [(hx l).2]; exact Finset.single_le_sum (fun i _ => ht_nonneg_of_number_field (x i)) (Finset.mem_univ l))
    a b (by rw [pairing_sub_left]; exact_mod_cast hineq _ hlt)
  · have h_loc_8028 : (fun i => z.val (X.T i)) = (fun i : S.T => x (.inl i)) ∘ ConstantSectionPresentation :=
      funext fun i => by rw [hT]; exact (hx _).2
    rw [h_loc_8028, ← Function.iterate_succ_apply' G 5] at h_loc_22248
    obtain ⟨H, hH, exists_weighted_homogeneous_monic_relation, h_loc_19600, exi_115⟩ := bounded_coordinates_of_comp ConstantSectionPresentation h_loc_22248
    exact ⟨H, hH, exists_weighted_homogeneous_monic_relation.trans (iterate_le_size_add_mul hG (by norm_num) le_rfl), h_loc_19600, exi_115⟩
  · exact iterate_le_size_add_mul hG (by norm_num) hg'
  · have h1 : (g' : ℝ) ≤ G^[6] g' := by exact_mod_cast le_iterate_of_growth hG 6 g'
    nlinarith


theorem intermediate_field_condition_of_lift_1 : coset_growth_of_vojta_and_lift := by
  intro h_mem_1944 h_loc_17789 G G' hL h_loc_2020 h_mem_229 h_loc_6384 h_loc_19122 hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT h_loc_14065 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', ConstantSectionPresentation, h_loc_732, h_loc_18029, hSp, h_lt_505⟩ := h_loc_6384 g σ ν F ρ S x v c hcard hρ hS hT h_loc_14065
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (growth_iterate_bounds (finite_field_theorem G hG h_loc_2020 g σ ν F S X c' x' c x h_loc_18029 hSp hind)
      (iterate_le_lift hL (by norm_num) g))
  obtain ⟨v', hT', hv', blo_104⟩ := polynomial_operator_theorem G hG h_loc_2020 h_mem_229 g σ ν ρ S X c' x' hcard hρ h_loc_18029 h_lt_505
    (number_field_embedding_condition_holds_2 σ ν X.K F ρ x' x (specializes_right hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, aev_100, x₀, e, hFG, h_loc_4304, h_loc_2086⟩ := number_field_base_change_condition_holds number_field_extension_condition_proved h_loc_17789 σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, h_loc_15553, h_arg_14248, hrel⟩ :=
    effective_approximation_of_vojta h_mem_1944 G hG h_loc_2020 hSR g σ ν S X c' x' v' ConstantSectionPresentation K₀ ι aev_100 x₀ e hcard h_loc_732 h_loc_18029 hv' blo_104 hFG h_loc_4304 h_loc_2086
  rcases finite_family_theorem_1 G hG h_loc_2020 h_loc_19122 g σ ν S X c' x' 𝒢 h_loc_18029 h_loc_15553 F c x hSp with hE | ⟨z, h_loc_22566, bounded_integral_weighted_coeff, hzx⟩
  · exact .inr (.inl (growth_iterate_bounds hE (iterate_le_lift hL (by norm_num) g)))
  have com_102 := number_field_descent_condition_holds number_field_extension_condition_proved σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => h_loc_22566 _ (h_arg_14248 s l)
  have hle : G^[60] g' ≤ G' g' := iterate_le_lift hL (by norm_num) g'
  refine .inr (.inr (bounded_field_coordinates_mono (hrel F g' r hg' hr z x v c h_loc_22566 hzx bounded_integral_weighted_coeff com_102 hV ?_ ?_)
    (iterate_le_lift hL (by norm_num) g)))
  · exact ((h_mem_1944 F).2.1 _ _ hle).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (ht_nonneg_of_number_field _)).trans (hc j)

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
