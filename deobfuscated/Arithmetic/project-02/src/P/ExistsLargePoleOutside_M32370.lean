import P.EvalWeightedHomogeneousScale_M31327

namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V IsLocalRing ValuationSubmonoids PolynomialValuation_11

theorem h_arg_13340.exists_large_pole_outside {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [Mie_100 K L] (o : PadicComplexValuation K L)
    (A : Finset (PadicComplexValuation K L)) : ∃ x : L, x ≠ 0 ∧ ∀ Q ≠ o, Q.1 x ≤ 1 ∧ (Q ∈ A → Q.1 x < 1) := by
  classical
  set D : Isr_100 K L := Finsupp.single o ((prime_matrix_condition_of_siegel_geometry K L : ℤ) + A.card) - ∑ Q ∈ A, field_range_le_of_ratios_generate Q with hD
  have := local_section_differential D
  have d : D.degree = prime_matrix_condition_of_siegel_geometry K L := by simp [hD]
  obtain ⟨x, hx, x0⟩ := exists_complex_zero_of_prime (D := D) (by omega)
  refine ⟨x, x0, fun Q ne => ?_⟩
  have e : D Q = -if Q ∈ A then 1 else 0 := by simp [hD, ne, Finsupp.single_apply]
  have := mem_divisor_space_iff.1 hx Q
  rw [e] at this
  refine ⟨this.trans ?_, fun a => this.trans_lt ?_⟩
  · rw [← WithZero.exp_zero, WithZero.exp_le_exp]; split_ifs <;> omega
  · rw [← WithZero.exp_zero, WithZero.exp_lt_exp, ite_eq_left a]; omega

theorem presentation_parameters_of_locality (h : ValuationLocality) : presentation_parameter_condition := by
  classical
  intro K L _ _ _ _ _ _ W hW f hf S sub ⟨V₁, h₁⟩ cl
  obtain ⟨_, _, hV, hb, hQ⟩ := h.basic K L W hW
  have fin := (h.closure K L W hW f hf).1.subset (Set.sdiff_subset (t := S))
  have : ∀ V : ValuationExtensionWithFrame L W, ∃ P Q, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W Q) = PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, P⟩ f := fun V => by
    obtain ⟨_, -⟩ := hV V
    obtain ⟨t, ht, -⟩ := Mie_100.ex (k := ResidueField W) (F := V.extended_coordinate_values)
    obtain ⟨P, -⟩ := exists_of_prescribed_valuation ht
    exact ⟨P, (h.uniform_test_bound K L W hW f hf _ (hb ⟨V, P⟩).1 ((hb ⟨V, P⟩).2 f).1).2.1⟩
  choose P Q e using this
  refine sub.antisymm (Set.sdiff_eq_empty.1 (by_contra fun ne => ?_))
  obtain ⟨x, x0, hx⟩ := h_arg_13340.exists_large_pole_outside (Q V₁) (fin.toFinset.image Q)
  obtain ⟨a, a0, ⟨V, mem_range_iff_mul_vec_eq, ev⟩, ha⟩ := eval_weighted_homogeneous_scale fin (Set.nonempty_iff_ne_empty.2 ne) x0 fun V => (hV V).2.1 _
  obtain ⟨_, -⟩ := hV V
  have val : ∀ R : PadicComplexValuation K L, R.1 (x / algebraMap K L a) = R.1 x := fun R => by rw [map_div₀, R.2.2 a a0, div_one]
  have off : ∀ p R, exists_column_choice_for_det_product W f (exists_etale_factorization_1 W R) = PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, p⟩ f → R ≠ Q V₁ := fun p R c d =>
    mem_range_iff_mul_vec_eq.2 (cl ⟨V₁, P V₁⟩ ⟨V, p⟩ h₁ mem_range_iff_mul_vec_eq.1 ((e V₁).symm.trans (d ▸ c)))
  have reg : ∀ p, x / algebraMap K L a ∈ PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V, p⟩ f := fun p =>
    h.locality K L W hW f hf _ (hb ⟨V, p⟩).1 ((hb ⟨V, p⟩).2 f).1 _
      (fun b m c => ha _ ⟨m, fun s => mem_range_iff_mul_vec_eq.2 (cl b ⟨V, p⟩ s mem_range_iff_mul_vec_eq.1 c)⟩) fun R c => val R ▸ (hx R (off p R c)).1
  have z : (Q V).1 (x / algebraMap K L a) < 1 := val _ ▸ (hx _ (off _ _ (e V))).2
    (Finset.mem_image_of_mem _ (fin.mem_toFinset.2 mem_range_iff_mul_vec_eq))
  have l := (((valuation_inclusion_iff (hQ (Q V)).1 (hb ⟨V, P V⟩).1).1 (e V)) _ ((e V).ge (reg _))).2
    (((hQ (Q V)).2 _).2.2.2 ⟨z.le, by rw [((Q V).ev_eq_zero_iff_valuation_lt_one z.le).2 z, map_zero]; exact zero_lt_one⟩)
  obtain ⟨p, hp⟩ := exists_of_prescribed_valuation (transcendental_of_valuation_ne_one (P V) (V.residue_ne_zero_iff_valuation_eq_one.2 (by
    rw [map_div₀, ev, div_self (by simpa using a0)])) (((hb ⟨V, P V⟩).2 _).2.2.1 l).2.ne)
  exact hp (((hb ⟨V, p⟩).2 _).2.1.1 (log_height_le_of_local_bounds (hb ⟨V, p⟩).1 (reg p))).2

end w_arith.UniformTestBounds
