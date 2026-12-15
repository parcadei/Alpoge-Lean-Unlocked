import P.InvariantSiegelFamily_M72022
import P.IntegralFieldRealization_M34098
set_option autoImplicit false

namespace ValuedFieldExtensions_3.Moc_101
open MvPolynomial IntermediateField ValuedFieldExtensions_6

theorem transfer_definable_iff_from_distinguished_model : admissible_growth := fun k Q _ _ _ _ E M δ I F Y hp hI hF nd hY h => by
  obtain ⟨c, F', c0, h1, h2⟩ := bounded_generated_family_transfer hp hI hF nd hY h
  exact ⟨c, F', c0, h1, h2, le_antisymm Ideal.map_comap_le fun P hP => mem_of_linear_projections (E := E) fun φ => Ideal.mem_map_of_mem _
    (linear_transfer_mem_ideal hI hY (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) φ hP)⟩

variable {Q L ι : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] {I : Ideal (MvPolynomial ι Q)} {F : ι → MvPolynomial ι Q} {δ : ℕ}
theorem hypersurface_bound_of_jacobian (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0) {N : ι → ℕ} {g : ι → ι → MvPolynomial ι Q}
    (h : ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I) {x : ι → L} (hx : I ≤ eval_eq_zero_of_mapped_theta_vanishing Q x) (i : ι) :
    IsIntegral (adjoin Q (Set.range (exists_ball_eventually_regular F x))) (x i) := by
  refine (D.is_integral_iff_polynomial_expansion (adjoin Q (Set.range (exists_ball_eventually_regular F x))).toSubalgebra (x i)).2 fun O hO => ?_
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_mem _
  have o a ha := (O.valuation_le_one_iff _).2 (hO a ha)
  have := (coordinate_pow_mem_of_homogeneous_system hI hF h O (fun _ _ _ => o _ (Subalgebra.algebraMap_mem _ _)) hx h0).trans
    (mul_le_one' le_rfl (Finset.sup_le fun j _ => o _ (subset_adjoin Q _ ⟨j, rfl⟩)))
  exact (O.valuation_le_one_iff _).1 ((valuation_le_coordinate_bound_1 O x i).trans ((pow_le_one_iff hδ).1 this))
theorem prime_quotient_substitution_relations [IsAlgClosed Q] (hp : I.IsPrime) (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0)
    (maps : ∀ P ∈ I, bind₁ F P ∈ I) (nd : ∀ x : ι → Q, I ≤ eval_eq_zero_of_mapped_theta_vanishing Q x → exists_ball_eventually_regular F x = 0 → x = 0) {G : MvPolynomial ι Q}
    (h : bind₁ F G ∈ I) : G ∈ I := by_contra fun n => by
  obtain ⟨L, _, _, -, x, rfl⟩ := D.exi_109 hp
  obtain ⟨N, g, hg⟩ := homogeneous_system_nonvanishing nd
  have e (P) (q : bind₁ F P ∈ eval_eq_zero_of_mapped_theta_vanishing Q x) : P ∈ eval_eq_zero_of_mapped_theta_vanishing Q (exists_ball_eventually_regular F x) := (aeval_bind₁ x F P).symm.trans q
  have : (eval_eq_zero_of_mapped_theta_vanishing Q (exists_ball_eventually_regular F x)).IsPrime := RingHom.ker_isPrime _
  have l := DerivationEmbeddingInvariance.quotient_trdeg_strict_anti (P := eval_eq_zero_of_mapped_theta_vanishing Q x) (Q := eval_eq_zero_of_mapped_theta_vanishing Q (exists_ball_eventually_regular F x))
    (lt_of_le_of_ne (fun P q => e P (maps P q)) fun q => n (q ▸ e G h))
  rw [← D.symplectic_transform_formula, ← D.symplectic_transform_formula] at l
  refine l.not_ge (rank_le_trdeg_of_algebraic _ ?_)
  rintro _ ⟨i, rfl⟩
  exact (hypersurface_bound_of_jacobian hI hF hδ hg le_rfl i).isAlgebraic

end ValuedFieldExtensions_3.Moc_101
