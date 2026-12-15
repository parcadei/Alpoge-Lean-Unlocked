module
public import P.SectionDivisibilityRelations_M77135

@[expose] public section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation
open MvPolynomial NumberField

section Values
variable {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F)

theorem val_eq_hom_of_mem {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem residue_congr_mul {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [val_eq_hom_of_mem z (mul_mem h h'), val_eq_hom_of_mem z h, val_eq_hom_of_mem z h', ← map_mul]
  rfl

theorem val_flip_signs {y : K} (h : y ∈ z.A) : z.val (-y) = -z.val y := by
  rw [val_eq_hom_of_mem z (neg_mem h), val_eq_hom_of_mem z h, ← map_neg]
  rfl

theorem val_100 : z.val 1 = 1 := by
  rw [val_eq_hom_of_mem z z.A.one_mem]
  exact map_one z.φ

theorem val_subtype_eq (y : z.A) : z.val (z.A.subtype y) = z.φ y := dif_pos y.2

theorem place_val_zero : z.val 0 = 0 := by
  rw [val_eq_hom_of_mem z z.A.zero_mem]
  exact map_zero z.φ

end Values

section h_arg_6265
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem map_eval_nested_mv_polynomial (k : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    k (eval_nested_mv_polynomial c x f) = eval_nested_mv_polynomial (k ∘ c) (k ∘ x) f := by
  simp only [eval_nested_mv_polynomial, coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim, RingHom.ext_int (k.comp (Int.castRingHom S)) (Int.castRingHom S')]

theorem derivation_eval_nested_polynomial (k : S →+* S') (c : γ → S) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    k (eval_polynomial_mv_polynomial c x Θ a) = eval_polynomial_mv_polynomial (k ∘ c) (k ∘ x) (k Θ) a := by
  unfold eval_polynomial_mv_polynomial
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun f => map_eval_nested_mv_polynomial k c x f

theorem map_aeval_int (k : S →+* S') (c : γ → S) (g : MvPolynomial γ ℤ) : k (aeval c g) = aeval (k ∘ c) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (k.comp (algebraMap ℤ S)) (algebraMap ℤ S')]

end h_arg_6265

section pointed_polynomial_specialization_condition
variable {K F γ ι : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (c : γ → K) (x : ι → K)
  (hc : ∀ g, c g ∈ z.A) (hx : ∀ i, x i ∈ z.A)
include hc hx

theorem place_eval_nested (f : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c x f ∈ z.A ∧ z.val (eval_nested_mv_polynomial c x f) = eval_nested_mv_polynomial (z.val ∘ c) (z.val ∘ x) f := by
  have e := map_eval_nested_mv_polynomial z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) f
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_eq, map_eval_nested_mv_polynomial, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (val_eq_hom_of_mem z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (val_eq_hom_of_mem z (hx i)).symm]

theorem eval_nested_mem (Θ : K) (hΘ : Θ ∈ z.A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    eval_polynomial_mv_polynomial c x Θ a ∈ z.A ∧ z.val (eval_polynomial_mv_polynomial c x Θ a) = eval_polynomial_mv_polynomial (z.val ∘ c) (z.val ∘ x) (z.val Θ) a := by
  have e := derivation_eval_nested_polynomial z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) ⟨Θ, hΘ⟩ a
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl,
    show z.A.subtype ⟨Θ, hΘ⟩ = Θ from rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_eq, derivation_eval_nested_polynomial, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (val_eq_hom_of_mem z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (val_eq_hom_of_mem z (hx i)).symm,
    ← val_eq_hom_of_mem z hΘ]

end pointed_polynomial_specialization_condition

theorem place_aeval {K F γ : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (c : γ → K) (hc : ∀ g, c g ∈ z.A)
    (g : MvPolynomial γ ℤ) : aeval c g ∈ z.A ∧ z.val (aeval c g) = aeval (z.val ∘ c) g := by
  have e := map_aeval_int z.A.subtype (fun j => (⟨c j, hc j⟩ : z.A)) g
  rw [show (z.A.subtype ∘ fun j => (⟨c j, hc j⟩ : z.A)) = c from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_eq, map_aeval_int, show (z.φ ∘ fun j => (⟨c j, hc j⟩ : z.A)) = z.val ∘ c from funext fun j => (val_eq_hom_of_mem z (hc j)).symm]

theorem derivation_jacobian_comp_perm {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K) (u : Fin s → K)
    (π : Equiv.Perm (Fin s)) : der_108 d (u ∘ π) = ((Equiv.Perm.sign π : ℤ) : K) * der_108 d u := by
  unfold der_108
  exact Matrix.det_permute' π (Matrix.of fun a i => d a (u i) / u i)

theorem jacobian_permute_eq_or_neg {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K)
    (u : Fin s → K) (π : Equiv.Perm (Fin s)) : der_108 d (u ∘ π) = der_108 d u ∨ der_108 d (u ∘ π) = -der_108 d u := by
  rw [derivation_jacobian_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem intermediate_field_polynomial_criterion_13 : intermediate_field_relation_condition := by
  intro model 𝒟 gate X hs B _ ξ _ hξ
  classical
  obtain ⟨t, hgen⟩ := X.local_field_condition_5
  let c : {y // y ∈ t} → X.K := Subtype.val
  have hκ : X.κ = IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← hgen]
    congr 1
    ext y
    simp [c]
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, valuation_transfer_of_weights, hcomplete, hdl, hW, h_le_2620, hph, hfr⟩ := model X hs _ c hκ B ξ hξ
  choose node perm hπ using hfr
  let G : Finset X.K := t ∪ Finset.univ.image X.T ∪ {ϑ, (eval_nested_mv_polynomial c X.T 𝓜.dl)⁻¹} ∪ Finset.univ.image v ∪
    Finset.univ.image (fun p : B × Fin X.s => ξ p.1 p.2) ∪ Finset.univ.image (fun β => der_108 X.D (ξ β))
  refine ⟨t, G, fun y hy => ?_, fun y hy => by simp [G, hy], fun i => by simp [G], ?_⟩
  · rw [← hgen]
    exact IntermediateField.subset_adjoin ℚ _ hy
  intro δ hδ C
  obtain ⟨e, he⟩ := gate _ Φ B' X.s 𝓜 (witt_constraint_polynomials c) hs valuation_transfer_of_weights hcomplete δ hδ C
  refine ⟨e, fun d hd r hr => ?_⟩
  obtain ⟨ρ, hρ, hF⟩ := he d hd r hr
  refine ⟨ρ, hρ, fun F _ _ exists_weighted_homogeneous_monic_relation z J hA hdisc hS hC a b hsum => ?_⟩
  have hc : ∀ g, c g ∈ z.A := fun g => hA _ (by simp [G, c])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (by simp [G])
  have theta_pos_1 : ϑ ∈ z.A := hA _ (by simp [G])
  have hinv : (eval_nested_mv_polynomial c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (by simp [G])
  have wed_100 : ∀ f, v f ∈ z.A := fun f => hA _ (by simp [G])
  have hL : ∀ β, der_108 X.D (ξ β) ∈ z.A := fun β => hA _ (by simp [G])
  obtain ⟨h_mem_2317, h_arg_10916⟩ := place_eval_nested z c X.T hc hT 𝓜.dl
  have h_loc_17790 : eval_nested_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_arg_10916]
    intro h0
    have h1 := residue_congr_mul z h_mem_2317 hinv
    rw [mul_inv_cancel₀ hdl, val_100, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_exists_135 : graded_configuration_bound (witt_constraint_polynomials c) (z.val ∘ c) := by
    intro g hg
    rw [← (place_aeval z c hc g).2, (RingHom.mem_ker).1 hg, place_val_zero]
  have hW' : eval_polynomial_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (eval_nested_mem z c X.T hc hT ϑ theta_pos_1 𝓜.W).2, hW, place_val_zero]
  have h_loc_19880 : ∀ f, eval_nested_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      eval_polynomial_mv_polynomial (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_arg_10916, ← (eval_nested_mem z c X.T hc hT ϑ theta_pos_1 (𝓜.el f)).2, ← h_le_2620 f, Function.comp_apply,
      residue_congr_mul z h_mem_2317 (wed_100 f)]
  have hj : ∀ β, (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = z.val (der_108 X.D (ξ β)) ∨
      (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = -z.val (der_108 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases jacobian_permute_eq_or_neg X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← residue_congr_mul z (wed_100 _) (hL β), h1, val_100]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_flip_signs z (hL β), ← residue_congr_mul z (wed_100 _) (neg_mem (hL β)), h1, val_100]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = w (z.val (der_108 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have h_loc_12362 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = p (z.val (der_108 X.D (ξ β))) := fun p β => hw p.1 β
  have h_loc_10287 : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.normalized_coordinate_ratio (node β))))⁻¹ = p (z.val (der_108 X.D (ξ β))) := fun p β => hw p.1 β
  have h_exists_120 : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : adelic_height (fun β => (z.val (v (𝓜.normalized_coordinate_ratio β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = adelic_height (fun β => z.val (der_108 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold adelic_height
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [h_loc_12362]
    · refine finsum_congr fun w => ?_
      simp only [Function.comp_apply]
      rw [h_loc_10287]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((h_exists_120 w (b w)).1 h1) h2
      · exact absurd ((h_exists_120 w (b w)).2 h2) h1
      · rfl
  exact hF F exists_weighted_homogeneous_monic_relation J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hdisc h_exists_135 (fun g => hS _ g.2)
    (hC _ (by simp [G])) (fun f => hC _ (by simp [G])) h_loc_17790 hW' h_loc_19880 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)

end w_arith.V.ParametricPolynomialPresentation
