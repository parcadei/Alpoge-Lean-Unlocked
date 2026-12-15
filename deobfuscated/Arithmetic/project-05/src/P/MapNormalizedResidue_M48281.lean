module
public import P.MapNormalizedResidue_M53819
public import P.PowerProductLtTwoPow_M64185
public import P.Bounded_M62184

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.four_term_bounds.AnalyticPolynomial_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core w_arith.exists_symplectic_action_with_shift.DifferentialExactness

section Evaluation
variable {γ ι : Type}

theorem map_normalized_residue {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (normalized_residue_map c x P) = normalized_residue_map c (k ∘ x) P := by
  simp only [normalized_residue_map, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

theorem map_residue_weighted_subobject {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (residue_weighted_subobject c x Θ a) = residue_weighted_subobject c (k ∘ x) (k Θ) a := by
  simp only [residue_weighted_subobject]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => map_normalized_residue k c x P

end Evaluation

theorem bounded_coeff_degree_induction {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic) {b : ℕ}
    (hb : ∀ k, (W.coeff k).totalDegree ≤ b) (n : ℕ) : ∀ (F : Polynomial (MvPolynomial σ ℤ)) (d : ℕ),
      (∀ k, n ≤ k → F.coeff k = 0) → (∀ k, (F.coeff k).totalDegree ≤ d) →
      ∀ k, ((F %ₘ W).coeff k).totalDegree ≤ d + n * b := by
  induction n with
  | zero =>
    intro F d hF _ k
    have zero : F = 0 := Polynomial.ext fun j => hF j (Nat.zero_le j)
    simp [zero]
  | succ n ih =>
    intro F d hF hd k
    by_cases hn : n < W.natDegree
    · rw [(Polynomial.modByMonic_eq_self_iff hW).2]
      · exact (hd k).trans (Nat.le_add_right _ _)
      · rw [Polynomial.degree_eq_natDegree hW.ne_zero]
        exact (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun j hj => hF j (by omega)
    have coeff : ∀ j, (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))).coeff j = F.coeff j -
        if n - W.natDegree ≤ j then W.coeff (j - (n - W.natDegree)) * F.coeff n else 0 := fun j => by
      rw [Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
    have sta_101 : F %ₘ W = (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))) %ₘ W := by
      rw [Polynomial.sub_modByMonic, Polynomial.self_mul_modByMonic hW, sub_zero]
    rw [sta_101]
    refine (ih _ (d + b) (fun j hj => ?_) (fun j => ?_) k).trans (le_of_eq (by ring))
    · rw [coeff, if_pos (by omega)]
      rcases hj.eq_or_lt with rfl | hj
      · rw [show n - (n - W.natDegree) = W.natDegree by omega, hW.coeff_natDegree, one_mul, sub_self]
      · rw [hF j hj, Polynomial.coeff_eq_zero_of_natDegree_lt (p := W) (by omega), zero_mul, sub_zero]
    · rw [coeff]
      refine (totalDegree_sub _ _).trans (max_le ((hd j).trans (Nat.le_add_right _ _)) ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hb _) (hd n)).trans (add_comm b d).le)
      · simp

def factorial_two_pow_mul_self (b : ℕ) : ℕ := 1 + b + b + (b + (2 * b + 1) * b)

variable {γ Φ B : Type} [Fintype Φ] [Fintype B] {s : ℕ}

theorem projective_size_le_extension_bound {𝓜 : ProjectiveImageCriterion γ s Φ B} {b : ℕ} (h : projective_coset_condition b 𝓜) :
    presentation_index_count 𝓜 ≤ factorial_two_pow_mul_self b := by
  obtain ⟨hdl, hW, h_le_2620, -, hP⟩ := h
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Finset.sup_le fun β _ => (hP β).1) 1) hdl.1)
    (Finset.sup_le fun t _ => bounded_coeff_degree_induction 𝓜.monic.1 (fun k => (hW.2 k).1) _ _ _
      (fun k hk => ?_) (fun k => ?_) _)
  · have ha := t.2.1.2
    have hd := (h_le_2620 t.1).1
    have hρ := hW.1
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((h_le_2620 t.1).2 _).1
    · simp

theorem exists_equivalent_projective_model (𝓜 : ProjectiveImageCriterion γ s Φ B) {g : ℕ} (hg : presentation_index_count 𝓜 ≤ g) (c : γ → ℤ) (hc : 𝓜.PolynomialTraceRealization c) :
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : InvertibleGeneratorFrames ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
      (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.exists_scaled_comparison_maps β = M.gen (𝓜.normalized_coordinate_ratio β)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
        (Θ : TruncatedWittVector p n S), IsUnit (normalized_residue_map c T 𝓜.dl) → residue_weighted_subobject c T Θ 𝓜.W = 0 →
        ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
          ∀ f, normalized_residue_map c T 𝓜.dl * χ (M.gen f) = residue_weighted_subobject c T Θ (𝓜.el f) := by
  classical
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

theorem projective_count_estimate (h_le_8086 : ∀ (p : ℕ) [Fact p.Prime], comparison_map_specialization_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p)) (𝓜 : ProjectiveImageCriterion γ s Φ B) (hs : 0 < s)
    {g c' : ℕ} (hg : presentation_index_count 𝓜 ≤ g) (hc' : 1 ≤ c')
    (h_loc_18314 : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c') {l A : ℕ}
    (𝒜 : integral_parameter_family γ Φ B s A)
    (hA : projective_image_bound_1 𝓜 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') (27 * g * s ^ 2 * (4 * c')) 𝒜) (κ : γ → ℤ)
    (hκ : 𝓜.PolynomialTraceRealization κ) (p : ℕ) [Fact p.Prime] (hp : 2 * 2 ^ l ≤ p) (h_loc_15843 : A < p) :
    ∃ (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : Fin s => 2 ^ l + 1)
      (R : FramedExponentData B s A → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
      Q₀ ≠ 0 ∧ Q₀ ∈ weight_filtration_1 p _ _ 1 (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      ∀ f, R f ∈ weight_filtration_1 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        R f ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        𝒜.CommonFormallyEtaleHypersurfaceChart κ p (2 ^ l + 1) f Q₀ (R f) := by
  obtain ⟨𝒜', _, M, hfr, scaled_root_bound, h_loc_10227, hχ⟩ := exists_equivalent_projective_model 𝓜 hg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, h_ne_zero_368, h_le_3407, h_mem_1698⟩ := h_le_8086 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    h_loc_18314
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : FramedExponentData B s A, ∃ R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ weight_filtration_1 p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ weight_filtration_1 p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.CommonFormallyEtaleHypersurfaceChart κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.atlas_exponent_condition p (PrimeLocalAnalysis.padic_matrix_set_transform p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.witt_root_ceiling_bounds
        f.exi_112 (f.framed_exponent_bound_1 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have h_loc_17384 : f.exi_112 = 0 := by simp [FramedExponentData.exi_112, hk]
        by_cases he : f.witt_root_ceiling_bounds = 0
        · have hN : f.framed_exponent_bound_1 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [FramedExponentData.framed_exponent_bound_1, hk,      he]
          rw [h_loc_17384, hN, zero_mul, he]
          exact (h_mem_1698 f.1).1
        · have hN : f.framed_exponent_bound_1 l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.witt_root_ceiling_bounds i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [FramedExponentData.framed_exponent_bound_1, hk,      he]
          rw [h_loc_17384, hN]
          refine (h_mem_1698 f.1).2.1 f.witt_root_ceiling_bounds ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast h_loc_15843
          rw [abs_lt]
          simp only [FramedExponentData.witt_root_ceiling_bounds]
          constructor <;> linarith [hb.1,   hb.2]
      · have h_loc_17384 : f.exi_112 = 1 := by simp [FramedExponentData.exi_112, hk]
        have hN : f.framed_exponent_bound_1 l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [FramedExponentData.framed_exponent_bound_1, hk]
        rw [h_loc_17384, hN]
        exact (h_mem_1698 f.1).2.2 f.witt_root_ceiling_bounds
    obtain ⟨R, h1, h2, h3⟩ := projective_trace_frame_criterion 𝓜 𝒜 hA κ hκ p M hfr scaled_root_bound h_loc_10227 (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff projection_intertwines_matrix.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff projection_intertwines_matrix.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, h_ne_zero_368, ?_, hR⟩
  refine mem_iff_support_weight_le.2 fun e he => (mem_iff_support_weight_le.1 h_le_3407 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith

end w_arith.exists_symplectic_action_with_shift.four_term_bounds.AnalyticPolynomial_1
