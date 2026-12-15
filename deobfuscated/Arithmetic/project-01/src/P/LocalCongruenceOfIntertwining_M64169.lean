import P.AffineRelationSystem_M41489
import P.GOfLefschetzAndSymmetricOperators_M56709
import P.MatrixSubmoduleBoundCombined_M40629
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.P
end ValuedPolynomialAlgebra.P
namespace AlgebraicCoordinates.P
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.P
variable [lie_coordinate_transform]
open MvPolynomial ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 Sum
open Fintype (card)
noncomputable section
namespace LocalPolynomialBounds
variable {σ K Λ A B : Type} {g : ℕ}
theorem aeval_option_map_of_fixed [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (t : σ → A) (H : MvPolynomial σ ℤ) :
    φ (aeval t H) = aeval (fun i => φ (t i)) H := by
  rw [map_aeval, aeval_eq_eval₂Hom]
  exact congrArg (eval₂Hom · _ H) (Subsingleton.elim _ _)
theorem homogeneous_eval_ne_zero_and_place [Field A] [Fintype σ] [Fintype K] (O : ValuationSubring A) (y : σ → A) (e : K ≃ σ) : sup_coordinate_valuation O (fun k => y (e k)) = sup_coordinate_valuation O y :=
  le_antisymm (Finset.sup_le fun k _ => Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ _))
    (Finset.sup_le fun i _ => (congrArg (O.valuation <| y ·) (e.apply_symm_apply i)).ge.trans
      (Finset.le_sup (f := fun k => O.valuation (y (e k))) (Finset.mem_univ _)))
variable [Fintype σ] [DecidableEq σ]
def local_congruence_of_intertwining (μ : σ → Fin (g + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => μ i
def exists_generic_point_of_prime (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : MvPolynomial (K ⊕ Λ) ℤ := ∑ μ, X (inr (i μ)) * ∏ s, X (inl (e s)) ^ (μ s : ℕ)
theorem aeval_generic_polynomial_1 [CommRing A] [Algebra ℤ A] (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) (w : K → A) (m : Λ → A) :
    aeval (Sum.elim w m) (exists_generic_point_of_prime e i) = ∑ μ, m (i μ) * ∏ s, w (e s) ^ (μ s : ℕ) := by simp [exists_generic_point_of_prime]
theorem ex [Field A] [CharZero A] {π : MvPolynomial σ ℚ} (h : π.totalDegree ≤ g) (w : σ → A) :
    ∑ μ : σ → Fin (g + 1), (π.coeff (local_congruence_of_intertwining μ) : A) * ∏ s, w s ^ (μ s : ℕ) = aeval w π := by
  rw [aeval_def, eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image (local_congruence_of_intertwining (g := g))) (fun d m => Finset.mem_image.2 ⟨fun i => ⟨d i,
    Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree π i).trans h))⟩, Finset.mem_univ _,
      Finsupp.ext fun _ => rfl⟩) fun d _ n => by rw [notMem_support_iff.1 n, map_zero, zero_mul],
    Finset.sum_image fun _ _ _ _ h => _root_.funext fun i => Fin.ext (DFunLike.congr_fun h i)]
  rfl
theorem smooth_transition_chain_rule (h : card σ ≤ g) : Le 3 (T 0 g) (card (σ → Fin (g + 1))) := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact ((Le.measure_singleton_eq_zero (le_iterate 0 g)).add .exists_exponential_counting_parameters).pow (.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 h))
theorem bounded_generic_point (h : card σ ≤ g) (e : σ → K) (i : (σ → Fin (g + 1)) → Λ) : Bounded_1 (T 4 g) (exists_generic_point_of_prime e i) :=
  have x : ∀ o, Bounded_1 1 (X o : MvPolynomial (K ⊕ Λ) ℤ) := (block_diagonal_adjoint _ σ 0 0 0 0).2.2.1
  (block_diagonal_adjoint _ σ _ _ _ 0).1 (flat_local_transfer_1 4 0 ((Le.add .exists_exponential_counting_parameters ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 0 h)).mul (.measure_singleton_eq_zero (le_iterate 0 g)))).add (smooth_transition_chain_rule h)))
    ((block_diagonal_adjoint _ _ (1 + card σ * g) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => (block_diagonal_adjoint _ σ _ _ _ _).2.2.2.2.2.2.1 (x _)
      ((block_diagonal_adjoint _ σ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun s _ => (block_diagonal_adjoint _ σ _ g _ 0).1 ((mul_one _).trans_le (μ s).is_le)
        ((block_diagonal_adjoint _ σ 1 0 _ 0).2.2.2.2.2.2.2.1 (x _) _)).2).1
end LocalPolynomialBounds
open LocalPolynomialBounds
attribute [local irreducible] T W in
theorem even_theta_relations_of_arithmetic_data (ht : weighted_degree_sequence_condition) : even_theta_valuation_condition_1 := fun L κ B₀ A₁ A₂ ι 𝒜 τ ρ _ _ _ _ _ _ _ _ _ _ _ n g e D w S π₁ π₂ F p q s b dg cr pro_100 c e0 d₁ d₂ bind_map_algebra_map bs hF hq weierstrass_invariants_and_torsion_mem => by
  classical
  have c₂ : card (B₀ ⊕ κ) ≤ g := le_of_add_le_right pro_100.2.1
  have c₁ : card B₀ ≤ g := le_of_add_le_left (Fintype.card_sum.ge.trans c₂)
  have bounded_rename_monomial_mul_var : ∀ {σ : Type} {a} {P : MvPolynomial σ ℤ}, Bounded_1 a P → a ≤ T 9 g → Bounded_1 (T 9 g) P := fun h l => (block_diagonal_adjoint _ κ _ _ _ 0).1 l h
  let Λ := A₁ × (B₀ → Fin (g + 1)) ⊕ A₂ × (B₀ ⊕ κ → Fin (g + 1))
  let θ : (B₀ ⊕ κ) ⊕ A₁ ⊕ A₂ → MvPolynomial ((B₀ ⊕ κ) ⊕ Λ) ℤ :=
    Sum.elim (fun l => X (inl l)) (Sum.elim (fun a => exists_generic_point_of_prime inl fun μ => inl (a, μ)) fun a => exists_generic_point_of_prime id fun μ => inr (a, μ))
  have h_loc_472 : ∀ o, Bounded_1 (T 4 g) (θ o) := by
    rintro (l | a | a)
    exacts [(block_diagonal_adjoint _ κ _ _ _ 0).1 (le_trans (by decide) (contains_special_linear_growth 4 g)) ((block_diagonal_adjoint _ κ 0 0 0 0).2.2.1 _), bounded_generic_point c₁ _ _, bounded_generic_point c₂ _ _]
  let lam : Λ → ℚ := Sum.elim (fun a => (π₁ a.1).coeff (local_congruence_of_intertwining a.2)) fun a => (π₂ a.1).coeff (local_congruence_of_intertwining a.2)
  have e1 : ∀ o, aeval (Sum.elim w fun l => (lam l : L)) (θ o) =
      Sum.elim w (Sum.elim (fun a => aeval (w ∘ inl) (π₁ a)) fun a => aeval w (π₂ a)) o := by
    rintro (l | a | a)
    exacts [aeval_X _ _, (aeval_generic_polynomial_1 _ _ _ _).trans (ex (d₁ a) (w ∘ inl)), (aeval_generic_polynomial_1 _ _ _ _).trans (ex (d₂ a) w)]
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .measure_singleton_eq_zero (exists_alg_hom_of_relations 0 h)
  obtain ⟨mu, h1, h2⟩ := ht L _ Λ ι 𝒜 n (T 9 g) e D w S lam (fun a => aeval θ (F a)) (fun a => card (ρ a)) (fun _ => card τ)
    (fun a i => θ (inr (inr (p a ((Fintype.equivFin _).symm i))))) (θ (inr (inr q))) (fun a k => s a ((Fintype.equivFin τ).symm k)) cr
    ⟨pro_100.1, exists_alg_hom_of_relations 9 pro_100.2.1, fun l => (pro_100.2.2 l).imp fun _ h => ⟨h.1, bounded_rename_monomial_mul_var h.2.1 (le_iterate 9 g), h.2.2⟩⟩ (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, add_assoc _ e]
      exact flat_local_transfer_1 6 0 ((((G 3 (by omega)).mul (smooth_transition_chain_rule c₁)).add ((G 3 (by omega)).mul (smooth_transition_chain_rule c₂))).add (G 5 (by omega)))) e0
    (fun a => bounded_rename_monomial_mul_var ((block_diagonal_adjoint _ _ g _ _ 0).2.2.2.2.2.2.2.2.2.2.2.1 (bind_map_algebra_map a) θ h_loc_472)
      (flat_local_transfer_1 2 4 ((Le.measure_singleton_eq_zero (le_iterate 4 g)).add ((Le.measure_singleton_eq_zero (le_iterate 4 g)).mul (.measure_singleton_eq_zero le_rfl)))))
    (bounded_rename_monomial_mul_var (h_loc_472 _) (transform_mono (by omega) le_rfl)) (fun a => ⟨fun _ => bounded_rename_monomial_mul_var (h_loc_472 _) (transform_mono (by omega) le_rfl), fun _ => bounded_rename_monomial_mul_var (bs _ _) (le_iterate 9 g)⟩)
    (fun a => by rw [comp_aeval_apply, _root_.funext e1]; exact hF a) ((e1 _).trans_ne hq) fun a i => by
      rw [e1, e1, _root_.funext fun O => homogeneous_eval_ne_zero_and_place O (fun k => aeval w (s a k)) (Fintype.equivFin τ).symm]
      exact weierstrass_invariants_and_torsion_mem a _
  refine ⟨fun a => ∑ μ, mu (inl (a, μ)) * ∏ t, (b t : base_field) ^ (μ t : ℕ),
    fun x a => aeval (Sum.elim (fun l => ((Sum.elim b x l : matrix_index_space) : base_field)) mu) (θ (inr (inr a))), fun x u hu sp => ?_⟩
  have e2 : ∀ a, aeval (Sum.elim (fun l => ((Sum.elim b x l : matrix_index_space) : base_field)) mu) (aeval θ (F a)) = aeval u (F a) := fun a => by
    rw [comp_aeval_apply, hu]
    refine congrArg (aeval · _) (_root_.funext ?_)
    rintro (l | a | a)
    exacts [aeval_X _ _, aeval_generic_polynomial_1 _ _ _ _, rfl]
  subst hu
  refine ⟨fun a => (e2 _).symm.trans (h1 _ sp a), fun H H1 ne hH => ?_⟩
  obtain ⟨h3, h4⟩ := h2 lie_coordinate_transform.K (Sum.elim b x) H _ dg H1
    (fun f z => (map_eq_zero (algebraMap matrix_index_space base_field)).1 ((aeval_option_map_of_fixed _ _ f).trans (sp f z))) ne fun l =>
    (ArithmeticPolynomials_5.C.HomogeneousCoordinates.affine_height_embedding_1 (algebraMap matrix_index_space base_field) _).ge.trans (le_of_eq_of_le (b := affineHeight_1 ![1, ((Sum.elim b x l : matrix_index_space) : base_field)])
      (congrArg affineHeight_1 (_root_.funext (Fin.forall_fin_two.2 ⟨map_one (algebraMap matrix_index_space base_field), rfl⟩))) (hH l))
  refine ⟨(e2 _).symm.trans_ne h3, fun a wed_100 => ?_⟩
  have := h4 a (Finset.univ.map .inl) fun O o => (wed_100 O fun l => o _ (Finset.mem_map_of_mem _ (Finset.mem_univ l))).imp fun ξ =>
    (homogeneous_eval_ne_zero_and_place O (fun k => aeval (Sum.elim b x) (s a k)) (Fintype.equivFin τ).symm).trans
  rw [Finset.card_map] at this
  refine le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg affineHeight_1 (_root_.funext fun i => ?_))
    (ValuedFieldExtensions_3.EmbeddingParameters.affine_height_comp_le _ (Fintype.equivFin (ρ a)))) e.cast_nonneg) (this.trans (add_le_add ((ArithmeticPolynomials_5.C.HomogeneousCoordinates.affine_height_embedding_1 (algebraMap matrix_index_space base_field) _).ge.trans
      (le_of_eq_of_le (congrArg affineHeight_1 (_root_.funext fun i => aeval_option_map_of_fixed _ _ _)) (ValuedFieldExtensions_3.EmbeddingParameters.affine_height_comp_le (fun k => aeval (fun l => ((Sum.elim b x l : matrix_index_space) : base_field)) (s a k))
        (Fintype.equivFin τ).symm))) le_rfl))
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

end
end AlgebraicCoordinates.P
