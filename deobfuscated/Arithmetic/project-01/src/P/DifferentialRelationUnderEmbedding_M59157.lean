module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual

namespace product_evaluation_congr

theorem differential_relation_under_embedding {K F : Type} [Field K] [Field F] [Algebra base_field K] [Algebra base_field F] (ι : K →ₐ[base_field] F)
    {n : ℕ} (z : K) (c y : Fin n → K)
    (h : KaehlerDifferential.D base_field K z = ∑ l, c l • KaehlerDifferential.D base_field K (y l)) :
    KaehlerDifferential.D base_field F (ι z) = ∑ l, ι (c l) • KaehlerDifferential.D base_field F (ι (y l)) := by
  letI : Algebra K F := ι.toRingHom.toAlgebra
  haveI : IsScalarTower base_field K F := IsScalarTower.of_algebraMap_eq fun r => (ι.commutes r).symm
  have := congrArg (KaehlerDifferential.map base_field base_field K F) h
  rw [KaehlerDifferential.map_D, map_sum] at this
  simp only [LinearMap.map_smul, KaehlerDifferential.map_D] at this
  refine this.trans (Finset.sum_congr rfl fun l _ => ?_)
  exact (algebraMap_smul F (c l) _).symm

end product_evaluation_congr

open product_evaluation_congr in
public theorem matrix_finiteness_condition : core_condition_beta := by
  intro hB _ J _ E _ _ F _ _ i g G e φ ψ x f hx complex_function_pairing
  classical
  have hD : ∀ j, ∃ D : Fin g → Derivation base_field (E j) (E j), ∀ z,
      KaehlerDifferential.D base_field (E j) z = ∑ l, D l z • KaehlerDifferential.D base_field (E j) (x j l) :=
    fun j => ((hB base_field (E j) g (x j)).2.2 (hx j)).2.2
  choose D hD using hD
  let a : ∀ j, Matrix (Fin g) (Fin g) (E j) := fun j k l => D j l (f j k)
  have hφ : ∀ j, φ j = ψ j * (a j).det := by
    intro j
    have h1 := (hB base_field (E j) g (x j)).1 (ψ j) (f j) (a j) (fun k => hD j (f j k))
    obtain ⟨c, -, hu⟩ := ((hB base_field (E j) g (x j)).2.2 (hx j)).1 (gram_form_eq_quadratic_of_sum base_field (φ j) (x j))
    rw [hu (φ j) rfl, hu (ψ j * (a j).det) (by rw [complex_function_pairing j, h1])]
  let B : J → Matrix (Fin g) (Fin g) F := fun j => (i j).toRingHom.mapMatrix (a j)
  let σ : Fin G ≃ Fin g × J := e.trans (Equiv.prodComm _ _)
  let x'' : J × Fin g → F := fun q => i q.1 (x q.1 q.2)
  let f'' : J × Fin g → F := fun q => i q.1 (f q.1 q.2)
  let A : Matrix (Fin G) (Fin G) F := (Matrix.blockDiagonal B).submatrix σ σ
  have key : ∀ q : J × Fin g, KaehlerDifferential.D base_field F (f'' q) =
      ∑ l, B q.1 q.2 l • KaehlerDifferential.D base_field F (x'' (q.1, l)) := fun q =>
    differential_relation_under_embedding (i q.1) (f q.1 q.2) (a q.1 q.2) (x q.1) (hD q.1 (f q.1 q.2))
  have hrel : ∀ n, KaehlerDifferential.D base_field F (f'' (e n)) =
      ∑ m, A n m • KaehlerDifferential.D base_field F (x'' (e m)) := by
    intro n
    have h1 : ∑ m, A n m • KaehlerDifferential.D base_field F (x'' (e m)) =
        ∑ p : Fin g × J, Matrix.blockDiagonal B (σ n) p • KaehlerDifferential.D base_field F (x'' (p.2, p.1)) :=
      Fintype.sum_equiv σ _ _ fun m => rfl
    rw [h1, Fintype.sum_prod_type, key]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Matrix.blockDiagonal_apply, ite_smul, zero_smul, σ, Equiv.trans_apply,
      Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have dif_105 : A.det = ∏ j, i j (a j).det := by
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
    exact Finset.prod_congr rfl fun j _ => ((i j).toRingHom.map_det (a j)).symm
  have hF := (hB base_field F G fun n => x'' (e n)).1 (∏ j, i j (ψ j)) (fun n => f'' (e n)) A hrel
  change gram_form_eq_quadratic_of_sum base_field (∏ j, i j (φ j)) (fun n => x'' (e n)) = gram_form_eq_quadratic_of_sum base_field (∏ j, i j (ψ j)) fun n => f'' (e n)
  rw [hF, dif_105, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun j _ => by rw [hφ j, map_mul]

end w_arith.AbelianHeights_1.Dual
