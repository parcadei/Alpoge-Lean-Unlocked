module
public import P.EliminationLocus_M95747

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {ι : Type} {d : ℕ}

private def indexed_polynomial_extension_1 (F : Polynomial (MvPolynomial (Fin d) ℂ)) (i : ι) :
    MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  F.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr (some i)))

private def point_coordinate_polynomial (d : ℕ) (p : ι → ℂ) (i₀ : ι) : MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  X (Sum.inr (some i₀)) - C (p i₀)

private def affine_direction_polynomial [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (j : Fin d) :
    MvPolynomial (Fin d ⊕ Option ι) ℂ :=
  -(∑ i, C (b j i) * (X (Sum.inr (some i)) - C (p i))) * X (Sum.inr none)

private def coordinate_specialization_ideal (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ)
    (p : ι → ℂ) (i₀ : ι) : Ideal (MvPolynomial (Fin d ⊕ Option ι) ℂ) :=
  Ideal.span (Set.range (fun i => indexed_polynomial_extension_1 (E i) i) ∪
    {rename Sum.inl N, X (Sum.inr none) * point_coordinate_polynomial d p i₀ - 1})

private def extended_chart_coordinates (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) :
    Fin d ⊕ Option ι → ℂ
  | Sum.inl j => eval x (coord j)
  | Sum.inr (some i) => x i
  | Sum.inr none => (x i₀ - p i₀)⁻¹

private lemma chart_ideal_le_eval_ker (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) (p : ι → ℂ)
    (i₀ : ι) {x : ι → ℂ} (hx : x ∈ elimination_locus coord E N) (eva_108 : x i₀ ≠ p i₀) :
    coordinate_specialization_ideal E N p i₀ ≤ RingHom.ker (eval (extended_chart_coordinates coord p i₀ x)) := by
  have hcomp : (eval (extended_chart_coordinates coord p i₀ x)).comp
      (rename (R := ℂ) (Sum.inl (β := Option ι))).toRingHom = eval (fun j => eval x (coord j)) := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [extended_chart_coordinates]
  rw [coordinate_specialization_ideal, Ideal.span_le]
  rintro f (⟨i, rfl⟩ | hf)
  · have h := hx.1 i
    rw [SetLike.mem_coe, RingHom.mem_ker]
    dsimp only [indexed_polynomial_extension_1]
    rw [Polynomial.hom_eval₂, hcomp]
    simpa [chart_pair_evaluation, Polynomial.eval_map, extended_chart_coordinates] using h
  · rcases hf with rfl | rfl
    · rw [SetLike.mem_coe, RingHom.mem_ker, eval_rename]
      exact hx.2
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      simp [point_coordinate_polynomial, extended_chart_coordinates, inv_mul_cancel₀ (sub_ne_zero.mpr eva_108)]

private lemma chart_coordinate_eval [Fintype ι] (coord : Fin d → MvPolynomial ι ℂ)
    (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) :
    (fun j => eval (extended_chart_coordinates coord p i₀ x) (affine_direction_polynomial b p j)) = normalized_coordinate_vector b p i₀ x := by
  funext j
  simp [affine_direction_polynomial, normalized_coordinate_vector, extended_chart_coordinates, div_eq_mul_inv]

private lemma chart_prime_ideal_condition [Fintype ι] (E : ι → Polynomial (MvPolynomial (Fin d) ℂ))
    (N : MvPolynomial (Fin d) ℂ) (hE : ∀ i, (E i).Monic) (hN : N ≠ 0) (p : ι → ℂ) (i₀ : ι)
    (b : Fin d → ι → ℂ) (Q : Ideal (MvPolynomial (Fin d ⊕ Option ι) ℂ)) (hQp : Q.IsPrime)
    (hQ : coordinate_specialization_ideal E N p i₀ ≤ Q) :
    ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧ aeval (affine_direction_polynomial b p) R ∈ Q := by
  by_contra hcon
  push Not at hcon
  let D := MvPolynomial (Fin d ⊕ Option ι) ℂ ⧸ Q
  let π : MvPolynomial (Fin d ⊕ Option ι) ℂ →ₐ[ℂ] D := Ideal.Quotient.mkₐ ℂ Q
  have hπ : ∀ f ∈ coordinate_specialization_ideal E N p i₀, π f = 0 := fun f hf =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (hQ hf)
  have h_loc_7372 : ∀ {κ : Type} (v : κ → MvPolynomial (Fin d ⊕ Option ι) ℂ)
      (R : MvPolynomial κ ℂ), π (aeval v R) = aeval (fun j => π (v j)) R := fun v R => by
    rw [← AlgHom.comp_apply, comp_aeval]
  let g : Fin d ⊕ Option ι → D := fun s => π (X s)
  let y : Fin d → D := fun j => g (Sum.inl j)
  have hind : AlgebraicIndependent ℂ (fun j => π (affine_direction_polynomial b p j)) := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro R hR
    by_contra hlo_118
    apply hcon R hlo_118
    rw [← h_loc_7372] at hR
    exact Ideal.Quotient.eq_zero_iff_mem.mp hR
  let T := Algebra.adjoin ℂ (Set.range y)
  let coordinate_valuation_data : MvPolynomial (Fin d) ℂ →+* T :=
    (aeval fun j => (⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : T)).toRingHom
  have h_loc_1514 : (algebraMap T D).comp coordinate_valuation_data = π.toRingHom.comp (rename Sum.inl).toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [coordinate_valuation_data, y, g]
  have hX : ∀ i, IsIntegral T (g (Sum.inr (some i))) := fun i => by
    refine ⟨(E i).map coordinate_valuation_data, (hE i).map coordinate_valuation_data, ?_⟩
    rw [Polynomial.eval₂_map, h_loc_1514]
    exact (Polynomial.hom_eval₂ (E i) (rename Sum.inl).toRingHom π.toRingHom
      (X (Sum.inr (some i)))).symm.trans (hπ _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
  set u := π (point_coordinate_polynomial d p i₀) with hu
  have hui : IsIntegral T u := by
    rw [hu, point_coordinate_polynomial, map_sub, MvPolynomial.algHom_C,
      IsScalarTower.algebraMap_apply ℂ T D]
    exact (hX i₀).sub isIntegral_algebraMap
  have hW : g (Sum.inr none) * u = 1 := by
    have h := hπ _ (Ideal.subset_span (Or.inr (Or.inr rfl)))
    rwa [map_sub, map_mul, map_one, sub_eq_zero] at h
  have hu0 : u ≠ 0 := fun h => by
    rw [h, mul_zero] at hW
    exact zero_ne_one hW
  have h_analytic_53 : IsAlgebraic T (g (Sum.inr none)) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu0) hui.isAlgebraic
      (by rw [mul_comm, hW]; exact isAlgebraic_one)
  have h_loc_12852 : aeval g = π := MvPolynomial.algHom_ext fun s => by simp [g]
  have htop : Algebra.adjoin ℂ (Set.range g) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top, h_loc_12852]
    exact Ideal.Quotient.mkₐ_surjective ℂ Q
  have halg : Algebra.IsAlgebraic T D := ⟨fun a => by
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic (s := Set.range g) ?_ ?_
    · rintro _ ⟨⟨s, rfl⟩, hs⟩
      rcases s with j | _ | i
      · exact absurd ⟨j, rfl⟩ hs
      · exact h_analytic_53
      · exact (hX i).isAlgebraic
    · exact isAlgebraic_algebraMap (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin ℂ (Set.range g))⟩
  have hle : Cardinal.mk (Fin d) ≤ Algebra.trdeg ℂ D := hind.cardinalMk_le_trdeg
  have hbasis := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℂ y hle
  apply hN
  apply hbasis.1
  rw [map_zero]
  have h := hπ _ (Ideal.subset_span (Or.inr (Or.inl rfl)))
  rw [← h, ← h_loc_12852, aeval_rename]
  rfl

theorem exists_polynomial_vanishing_on_normalized_locus : normalized_elimination_locus_relation := by
  intro ι _ d coord E N hE hN p i₀ b
  classical
  have hfin := (coordinate_specialization_ideal E N p i₀).finite_minimalPrimes_of_isNoetherianRing
  have hex : ∀ Q ∈ (coordinate_specialization_ideal E N p i₀).minimalPrimes, ∃ R : MvPolynomial (Fin d) ℂ,
      R ≠ 0 ∧ aeval (affine_direction_polynomial b p) R ∈ Q := fun Q hQ =>
    chart_prime_ideal_condition E N hE hN p i₀ b Q hQ.1.1 hQ.1.2
  choose! R hlo_118 matrix_submodule_condition_23 using hex
  refine ⟨∏ Q ∈ hfin.toFinset, R Q, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    exact fun Q hQ => hlo_118 Q (hfin.mem_toFinset.mp hQ)
  intro x hx eva_108
  have hmem : aeval (affine_direction_polynomial b p) (∏ Q ∈ hfin.toFinset, R Q) ∈
      (coordinate_specialization_ideal E N p i₀).radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro Q hQ
    rw [map_prod, ← Finset.mul_prod_erase _ _ (hfin.mem_toFinset.mpr hQ)]
    exact Q.mul_mem_right _ (matrix_submodule_condition_23 Q hQ)
  obtain ⟨k, hk⟩ := hmem
  have h := chart_ideal_le_eval_ker coord E N p i₀ hx eva_108 hk
  rw [RingHom.mem_ker, map_pow] at h
  have key : ∀ f : MvPolynomial (Fin d) ℂ, eval (extended_chart_coordinates coord p i₀ x)
      (aeval (affine_direction_polynomial b p) f) =
        eval (fun j => eval (extended_chart_coordinates coord p i₀ x) (affine_direction_polynomial b p j)) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | mul_X f j hf => rw [map_mul, map_mul, map_mul, hf, aeval_X, eval_X]
  rw [← chart_coordinate_eval coord b p i₀ x, ← key]
  exact (pow_eq_zero_iff'.mp h).1

end w_arith.AbelianHeights_1
