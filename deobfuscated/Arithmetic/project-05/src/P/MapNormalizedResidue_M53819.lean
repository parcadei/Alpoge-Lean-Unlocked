module
public import P.ExistsInvariantLeftIdentity_M93393

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.DifferentialExactness
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core

section Evaluation
variable {γ ι : Type}

private theorem map_normalized_residue {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (normalized_residue_map c x P) = normalized_residue_map c (k ∘ x) P := by
  simp only [normalized_residue_map, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

private theorem map_residue_weighted_subobject {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (residue_weighted_subobject c x Θ a) = residue_weighted_subobject c (k ∘ x) (k Θ) a := by
  simp only [residue_weighted_subobject]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => map_normalized_residue k c x P

theorem aeval_normalized_residue_map {S : Type} [CommRing S] (c : γ → ℤ) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (normalized_residue_map c (X : ι → MvPolynomial ι ℤ) P) = normalized_residue_map c y P := by
  have h := map_normalized_residue (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom c X P
  have e : ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom ∘ X) = y := funext fun i => aeval_X y i
  rw [e] at h
  exact h

theorem pderiv_specialization (c : γ → ℤ) (o : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv o (normalized_residue_map c (X : ι → MvPolynomial ι ℤ) P) = normalized_residue_map c X (pderiv (Sum.inr o) P) := by
  classical
  have hX : ∀ v : γ ⊕ ι, pderiv o (normalized_residue_map c (X : ι → MvPolynomial ι ℤ) (X v)) = normalized_residue_map c X (pderiv (Sum.inr o) (X v)) := by
    intro v
    cases v with
    | inl g => simp [normalized_residue_map, pderiv_X, Pi.single_apply]
    | inr i =>
      by_cases h : i = o
      · subst h; simp [normalized_residue_map, pderiv_X]
      · simp [normalized_residue_map, pderiv_X, Pi.single_apply, h]
  induction P using MvPolynomial.induction_on with
  | C a => simp [normalized_residue_map, pderiv_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hP, hX]

theorem normalized_residue_total_degree_le (c : γ → ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (normalized_residue_map c (X : ι → MvPolynomial ι ℤ) P).totalDegree ≤ P.totalDegree := by
  classical
  have hg : ∀ v : γ ⊕ ι, (Sum.elim (fun g => ((c g : ℤ) : MvPolynomial ι ℤ)) X v).totalDegree ≤ 1 := by
    intro v
    cases v with
    | inl g => rw [Sum.elim_inl, ← eq_intCast C (c g), totalDegree_C]; exact zero_le_one
    | inr i => rw [Sum.elim_inr, totalDegree_X]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [normalized_residue_map, coe_eval₂Hom, eval₂_monomial,
    show (Int.castRingHom (MvPolynomial ι ℤ)) (P.coeff m) = C (P.coeff m) from
      (eq_intCast _ _).trans (eq_intCast C _).symm]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m v) (hg v))

end Evaluation

section Construction
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (c : γ → ℤ)

abbrev coordinate_relation_polynomial_1 : MvPolynomial (Fin s) ℤ := normalized_residue_map c X 𝓜.dl

abbrev polynomial_space : Type :=
  AdjoinRoot (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (coordinate_relation_polynomial_1 𝓜 c))).comp (normalized_residue_map c X)))

def polynomial_model_coordinate (i : Fin s) : polynomial_space 𝓜 c :=
  AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (coordinate_relation_polynomial_1 𝓜 c)) (X i))

def polynomial_of_index (f : Φ) : polynomial_space 𝓜 c :=
  AdjoinRoot.of _ (IsLocalization.Away.invSelf (coordinate_relation_polynomial_1 𝓜 c)) * residue_weighted_subobject c (polynomial_model_coordinate 𝓜 c) (AdjoinRoot.root _) (𝓜.el f)

theorem localized_normalized_residue (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    normalized_residue_map c (polynomial_model_coordinate 𝓜 c) P =
      AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (coordinate_relation_polynomial_1 𝓜 c)) (normalized_residue_map c X P)) :=
  (map_normalized_residue ((AdjoinRoot.of _).comp (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (coordinate_relation_polynomial_1 𝓜 c)))) c X P).symm

theorem weighted_residue_root_eq_zero : residue_weighted_subobject c (polynomial_model_coordinate 𝓜 c) (AdjoinRoot.root _) 𝓜.W = 0 := by
  have e : normalized_residue_map c (polynomial_model_coordinate 𝓜 c) = (AdjoinRoot.of _).comp
      ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (coordinate_relation_polynomial_1 𝓜 c))).comp (normalized_residue_map c X)) :=
    RingHom.ext fun P => localized_normalized_residue 𝓜 c P
  rw [residue_weighted_subobject, e, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem specialized_residue_is_unit : IsUnit (normalized_residue_map c (polynomial_model_coordinate 𝓜 c) 𝓜.dl) := by
  rw [localized_normalized_residue]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

theorem residue_weighted_eq (f : Φ) :
    normalized_residue_map c (polynomial_model_coordinate 𝓜 c) 𝓜.dl * polynomial_of_index 𝓜 c f = residue_weighted_subobject c (polynomial_model_coordinate 𝓜 c) (AdjoinRoot.root _) (𝓜.el f) := by
  rw [localized_normalized_residue, polynomial_of_index, ← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_mul]

def presentation_index_count [Fintype Φ] [Fintype B] : ℕ :=
  1 + Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
      (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)

theorem residue_mul_root_pow_eq_sum (hW : 𝓜.W.Monic) (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    normalized_residue_map c (polynomial_model_coordinate 𝓜 c) 𝓜.dl * polynomial_of_index 𝓜 c x * AdjoinRoot.root _ ^ (a : ℕ) =
      ∑ b : Fin (𝓜.W.natDegree + 1), normalized_residue_map c (polynomial_model_coordinate 𝓜 c) (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)) *
        AdjoinRoot.root _ ^ (b : ℕ) := by
  rw [residue_weighted_eq]
  have hr := Polynomial.modByMonic_add_div (𝓜.el x * Polynomial.X ^ (a : ℕ)) 𝓜.W
  have h1 : residue_weighted_subobject c (polynomial_model_coordinate 𝓜 c) (AdjoinRoot.root _) (𝓜.el x) * AdjoinRoot.root _ ^ (a : ℕ) =
      residue_weighted_subobject c (polynomial_model_coordinate 𝓜 c) (AdjoinRoot.root _) ((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W) := by
    have e := congrArg (residue_weighted_subobject c (polynomial_model_coordinate 𝓜 c) (AdjoinRoot.root _)) hr
    have h_ne_zero_699 : Polynomial.eval₂ (normalized_residue_map c (polynomial_model_coordinate 𝓜 c)) (AdjoinRoot.root _) 𝓜.W = 0 := weighted_residue_root_eq_zero 𝓜 c
    simp only [residue_weighted_subobject, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, h_ne_zero_699, zero_mul,
      add_zero] at e ⊢
    exact e.symm
  rw [h1, residue_weighted_subobject, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hW)), ← Fin.sum_univ_eq_sum_range]

theorem inverse_scaled_product_eq_neg {A : Type} [CommRing A] (h_arg_2543 φp a a' b b' w u u' : A) (hph : h_arg_2543 * a * u' = -(φp * b * u))
    (ha : a * a' = 1) (hb : b * b' = 1) : h_arg_2543 * (b' * w) * u' = -(φp * (a' * w) * u) := by
  linear_combination (a' * b' * w) * hph - (h_arg_2543 * b' * w * u') * ha - (φp * a' * w * u) * hb

end Construction

theorem finite_prime_condition_27 : exists_residue_weighted_representation := by
  intro γ Φ B _ _ _ s 𝓜
  classical
  refine ⟨presentation_index_count 𝓜, by unfold presentation_index_count; omega, fun c hc => ?_⟩
  obtain ⟨-, hinv, scaled_root_bound, h_arg_9037, exists_square_parameter_configuration⟩ := hc (polynomial_space 𝓜 c) (polynomial_model_coordinate 𝓜 c) (AdjoinRoot.root _) (polynomial_of_index 𝓜 c)
    (specialized_residue_is_unit 𝓜 c) (weighted_residue_root_eq_zero 𝓜 c) (residue_weighted_eq 𝓜 c)
  have hT : (fun i => polynomial_of_index 𝓜 c (𝓜.fr 𝓜.root i)) = polynomial_model_coordinate 𝓜 c := funext scaled_root_bound
  have h_loc_3386 : ∀ β, 𝓜.arg (polynomial_of_index 𝓜 c) β =
      fun o : Option (Fin s) => polynomial_of_index 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have noe_100 : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < presentation_index_count 𝓜 := by
    unfold presentation_index_count; omega
  letI : Algebra ℤ (polynomial_space 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨polynomial_space 𝓜 c, inferInstance,
    { gen := polynomial_of_index 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      algebraic_of_affine_coordinates := 𝓜.algebraic_of_affine_coordinates
      adjoin_bound_of_root := 𝓜.adjoin_bound_of_root
      step := 𝓜.step
      P := fun β => normalized_residue_map c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (normalized_residue_total_degree_le c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := exists_square_parameter_configuration β hβ
        rw [h_loc_3386] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [aeval_normalized_residue_map]; exact h1
        · rw [pderiv_specialization, aeval_normalized_residue_map]; exact h2
        · rw [pderiv_specialization, aeval_normalized_residue_map]; exact h3
      jac := fun β => polynomial_of_index 𝓜 c (𝓜.normalized_coordinate_ratio β) * ∏ i, polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr β i))
      root_mul_prod_inverse_eq_one := by
        show polynomial_of_index 𝓜 c (𝓜.normalized_coordinate_ratio 𝓜.root) * ∏ i, polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [h_arg_9037, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← scaled_root_bound i]; exact (hinv _).1
      gen_prod_eq_neg_parent := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := exists_square_parameter_configuration β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show polynomial_of_index 𝓜 c (𝓜.normalized_coordinate_ratio β) * (∏ i, polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr β i))) * polynomial_of_index 𝓜 c (𝓜.u' β) =
          -(polynomial_of_index 𝓜 c (𝓜.normalized_coordinate_ratio (𝓜.par β)) * (∏ i, polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * polynomial_of_index 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact inverse_scaled_product_eq_neg _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := coordinate_relation_polynomial_1 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      pow_zero_eq := by simp
      polynomial_eq_2 := ⟨by rw [hT, aeval_normalized_residue_map]; exact specialized_residue_is_unit 𝓜 c,
        (normalized_residue_total_degree_le c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => normalized_residue_map c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (normalized_residue_total_degree_le c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [coordinate_relation_polynomial_1, aeval_normalized_residue_map]; exact residue_mul_root_pow_eq_sum 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl h_ne_zero_699 => ?_⟩
  · show (polynomial_of_index 𝓜 c (𝓜.normalized_coordinate_ratio β) * ∏ i, polynomial_of_index 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, polynomial_of_index 𝓜 c (𝓜.fr β i) =
      polynomial_of_index 𝓜 c (𝓜.normalized_coordinate_ratio β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (normalized_residue_map c X P) = normalized_residue_map c T P := fun P =>
      (map_normalized_residue (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => normalized_residue_map c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (coordinate_relation_polynomial_1 𝓜 c)) := by
      rw [coordinate_relation_polynomial_1, hφ]; exact hdl
    obtain ⟨h_loc_3617, hφ1⟩ : ∃ h_loc_3617 : Localization.Away (coordinate_relation_polynomial_1 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, h_loc_3617 (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (coordinate_relation_polynomial_1 𝓜 c)) (coordinate_relation_polynomial_1 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (coordinate_relation_polynomial_1 𝓜 c) hu P⟩
    have h_loc_24324 : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (coordinate_relation_polynomial_1 𝓜 c))).comp
        (normalized_residue_map c X))).eval₂ h_loc_3617 Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show h_loc_3617.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (coordinate_relation_polynomial_1 𝓜 c))).comp (normalized_residue_map c X)) =
          normalized_residue_map c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact h_ne_zero_699
    obtain ⟨χ, hχ, h_loc_18004⟩ : ∃ χ : polynomial_space 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = h_loc_3617 a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift h_loc_3617 Θ h_loc_24324, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have h_lt_811 : χ ∘ polynomial_model_coordinate 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, polynomial_model_coordinate, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (polynomial_of_index 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [scaled_root_bound i]; exact congrFun h_lt_811 i
    · show normalized_residue_map c T 𝓜.dl * χ (polynomial_of_index 𝓜 c f) = residue_weighted_subobject c T Θ (𝓜.el f)
      rw [← h_lt_811, ← h_loc_18004, ← map_normalized_residue, ← map_residue_weighted_subobject, ← map_mul, residue_weighted_eq]

end w_arith.exists_symplectic_action_with_shift.DifferentialExactness
