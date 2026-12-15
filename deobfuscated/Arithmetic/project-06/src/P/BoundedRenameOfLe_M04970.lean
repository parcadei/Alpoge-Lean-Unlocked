import P.UniformArithmeticBounds_M71333

noncomputable section
namespace w_arith.FieldPointFunctor
open w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open MvPolynomial AbcStatement_1 Height w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open Fintype (card)
open w_arith.RelativeForm_1 (EtaleSolution augmented_coordinate_pair_condition height_1)
variable {F : Type} [Field F]

private theorem bounded_rename_of_le {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem bounded_zero_1 {σ : Type} (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

private theorem eval_nested_rename_inr {γ ι : Type} (c : γ → F) (x : ι → F) (f : MvPolynomial ι ℤ) :
    w_arith.V.eval_nested_mv_polynomial c x (rename Sum.inr f) = aeval x f := by
  rw [w_arith.V.eval_nested_mv_polynomial, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_inr, aeval_def, algebraMap_int_eq]

private theorem subst_rename_inr {γ ι : Type} (c : γ → F) (f : MvPolynomial ι ℤ) :
    subst c (rename Sum.inr f) = map (algebraMap ℤ F) f := by
  rw [subst, aeval_rename, Sum.elim_comp_inr]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, map_X]

private theorem eval_complement_jacobian_eq_det {γ σ : Type} {r : ℕ} (c : γ → F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (x : σ ⊕ Fin r → F) :
    aeval x (complement_jacobian fun i => subst c (rename Sum.inr (ρ i))) =
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det := by
  rw [complement_jacobian, AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, subst_rename_inr, pderiv_map,
    aeval_map_algebraMap]

private theorem aeval_pderiv_rename_right {γ ι : Type} (c : γ → F) (x : ι → F) (l : ι) (f : MvPolynomial ι ℤ) :
    w_arith.V.eval_nested_mv_polynomial c x (pderiv (Sum.inr l) (rename Sum.inr f)) = aeval x (pderiv l f) := by
  rw [pderiv_rename Sum.inr_injective, eval_nested_rename_inr]

private def pointed_extension_of_relations (σ : Type) [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) : PointedFieldExtension σ r where
  γ := Empty
  c := Empty.elim
  s := card σ
  e := (Fintype.equivFin σ).symm.toEmbedding
  R := fun _ => 0
  ρ := fun i => rename Sum.inr (ρ i)

private theorem mem_mapped_univ {σ : Type} [Fintype σ] {r : ℕ} (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (i : σ) :
    i ∈ Finset.univ.map (pointed_extension_of_relations σ ρ).e :=
  Finset.mem_map.2 ⟨Fintype.equivFin σ i, Finset.mem_univ _, (Fintype.equivFin σ).symm_apply_apply i⟩

theorem multivariate_polynomial_criterion_16 : etale_solution_of_renamed_equations := by
  intro F _ _ σ _ _ r g ρ x v hρ hx wed_100
  obtain ⟨house_zero_2, h_loc_2086, h_loc_16134, htan⟩ := wed_100
  have : IsEmpty (pointed_extension_of_relations σ ρ).γ := inferInstanceAs (IsEmpty Empty)
  have tangent : ∀ s, augmented_coordinate_pair_condition (pointed_extension_of_relations σ ρ) Empty.elim x (v s) := fun s i => by
    rw [← htan s i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
    exact congrArg (v s l * ·) (aeval_pderiv_rename_right _ x l (ρ i))
  refine ⟨pointed_extension_of_relations σ ρ, Empty.elim, Matrix.of fun k => v ((pointed_extension_of_relations σ ρ).e k),
    ⟨Fintype.card_eq_zero.trans_le (Nat.zero_le g), fun _ => bounded_zero_1 g, fun i => bounded_rename_of_le Sum.inr_injective (hρ i)⟩,
    ⟨hx, fun i => (eval_nested_rename_inr _ x (ρ i)).trans (house_zero_2 i), ?_, ?_, h_loc_16134, tangent, ?_, ?_⟩,
    rfl, by simp only [height_1, Fintype.sum_empty, add_zero], fun i => rfl⟩
  · exact (eval_complement_jacobian_eq_det _ ρ x).trans_ne h_loc_2086
  · refine ⟨fun i hi => absurd (mem_mapped_univ ρ i) hi, fun w hw _ => funext fun l => hw l ?_⟩
    exact mem_mapped_univ ρ l
  · intro i j
    simp only [Matrix.of_apply, h_loc_16134, (pointed_extension_of_relations σ ρ).e.injective.eq_iff]
  · exact fun k => ⟨tangent _, fun i hi => absurd (mem_mapped_univ ρ i) hi⟩

end w_arith.FieldPointFunctor
