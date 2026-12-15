import P.Bounded_M84505

noncomputable section
namespace w_arith.UniformTestBounds.FiniteSpanBounds.LaurentSpan
open has_bounded_polynomial_representation.V Module WithZero
open scoped Classical LaurentSeries

variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem coeff_constant_of_ne_zero (J : L →ₐ[K] K⸨X⸩) (a : K) : J (algebraMap K L a) = HahnSeries.single 0 a := by
  rw [J.commutes]; simp [HahnSeries.algebraMap_apply']

theorem coeff_map_smul (J : L →ₐ[K] K⸨X⸩) (a : K) (z : L) (n : ℤ) : (J (a • z)).coeff n = a * (J z).coeff n := by
  rw [Algebra.smul_def, map_mul, coeff_constant_of_ne_zero, HahnSeries.coeff_single_zero_mul]

def eval_two_relation_of_algebraic_coefficients (J : L →ₐ[K] K⸨X⸩) (w : L) (D : Isr_100 K L) (n : ℤ) : Dual K (galois_double_theta_translate D) where
  toFun z := (J (z / w)).coeff n
  map_add' y z := by simp [add_div]
  map_smul' a z := by simp only [Submodule.coe_smul, smul_div_assoc, coeff_map_smul, RingHom.id_apply, smul_eq_mul]

theorem expansion_eq_div_coeff (J : L →ₐ[K] K⸨X⸩) (w : L) (D : Isr_100 K L) (n : ℤ) (z : galois_double_theta_translate D) :
    eval_two_relation_of_algebraic_coefficients J w D n z = (J (z / w)).coeff n := rfl

theorem laurent_product_coefficients (k : ℕ) (p q : K⸨X⸩) (hp : ∀ l < -(k : ℤ), p.coeff l = 0) (hq : ∀ l < 0, q.coeff l = 0) :
    (p * q).coeff (-1) = ∑ i : Fin k, p.coeff (-i - 1) * q.coeff i := by
  induction k generalizing p with
  | zero =>
    by_contra c
    obtain ⟨a, ha, b, hb, e⟩ := HahnSeries.support_mul_subset (x := p) (y := q) (a := -1) (by simpa using c)
    have h1 : ¬ a < -((0 : ℕ) : ℤ) := fun t => ha (hp a t)
    have h2 : ¬ b < 0 := fun t => hb (hq b t)
    simp only at e
    omega
  | succ k ih =>
    have e := ih (p - HahnSeries.single (-(k : ℤ) - 1) (p.coeff (-k - 1))) fun l hl => by
      rcases eq_or_ne l (-k - 1) with rfl | ne
      · simp
      · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne ne, hp l (by omega), sub_zero]
    have e' := HahnSeries.coeff_single_mul_add (r := p.coeff (-k - 1)) (x := q) (a := (k : ℤ)) (b := -k - 1)
    rw [show (k : ℤ) + (-k - 1) = -1 by ring] at e'
    rw [sub_mul, HahnSeries.coeff_sub, e', sub_eq_iff_eq_add] at e
    rw [e, Fin.sum_univ_castSucc]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by have := i.2; omega), sub_zero]
    rfl

theorem dual_pairing_dimension_bound {A B V : Type} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup V]
    [Module K V] [FiniteDimensional K A] [FiniteDimensional K B] [FiniteDimensional K V] (T : A →ₗ[K] V)
    (S : B →ₗ[K] Dual K V) (h : ∀ a b, S b (T a) = 0)
    (hd : finrank K V + finrank K T.ker + finrank K S.ker ≤ finrank K A + finrank K B) {v : V} (wed_100 : ∀ b, S b v = 0) :
    v ∈ T.range := by
  have m : ∀ v, v ∈ S.range.dualCoannihilator ↔ ∀ b, S b v = 0 := fun v => by
    rw [Submodule.mem_dualCoannihilator]
    exact ⟨fun t b => t _ ⟨b, rfl⟩, by rintro t _ ⟨b, rfl⟩; exact t b⟩
  have := T.finrank_range_add_finrank_ker
  have := S.finrank_range_add_finrank_ker
  have := Subspace.finrank_add_finrank_dualCoannihilator_eq S.range
  rw [Submodule.eq_of_le_of_finrank_le (S₁ := T.range) (S₂ := S.range.dualCoannihilator)
    (by rintro _ ⟨a, rfl⟩; exact (m _).2 (h a)) (by omega)]
  exact (m v).2 wed_100

variable [IsAlgClosed K] [Mie_100 K L]

theorem finrank_span_le_of_generic_relations {D E : Isr_100 K L} (N : Submodule K (galois_double_theta_translate D)) (h : ∀ z ∈ N, z.1 ∈ galois_double_theta_translate E) : finrank K N ≤ lie_residual_commutes E := by
  rw [← Submodule.finrank_map_subtype_eq]
  exact Submodule.finrank_mono (by rintro _ ⟨z, hz, rfl⟩; exact h z hz)

theorem gram_form_of_unit_bounds {d : Derivation K L L} {C : Isr_100 K L} (hd : d ≠ 0) (hC : frame_valuation_condition_1 d C) {x : PadicComplexValuation K L} {u : L}
    (hu : x.valuation_pow_degree_le_of_total_degree_le u = 1) (φ : L) (n : ℤ) : x.1 (φ / d u) ≤ exp n ↔ x.1 φ ≤ exp (C x + n) := by
  rw [map_div₀, (valuation_derivative_uniformizer_1 hd x hu).2, x.valuation_eq_exp_neg_valuation_exponent (valuation_derivative_uniformizer_1 hd x x.uniformizer_spec.2.1).1, ← hC x, div_le_iff₀ exp_pos, ← exp_add,
    add_comm]

end w_arith.UniformTestBounds.FiniteSpanBounds.LaurentSpan
