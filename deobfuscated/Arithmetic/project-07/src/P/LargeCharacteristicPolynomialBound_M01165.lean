import P.EqZeroOfGridVanishing_M83910

noncomputable section
namespace w_arith.Deduction_1.AnySector_1
open MvPolynomial w_arith.Deduction_1.BinaryValues_1 w_arith.Deduction_1.SectorPacking_1 PolynomialRelations_10
  PadicPolynomialData

namespace ProjectivePolynomial_1

def laurent_coeff_linear_map (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ) : BinaryPolynomial_1 :=
  ∑ d ∈ f.support, monomial d (φ (f.coeff d))

theorem eval_rational_projection (φ : Module.Dual ℚ ℝ) (f : MvPolynomial (Fin 2) ℝ)
    (x : Fin 2 → ℚ) : eval x (laurent_coeff_linear_map φ f) = φ (eval (fun i => (x i : ℝ)) f) := by
  have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun i k => (x i : ℝ) ^ k) =
      ((d.prod fun i k => x i ^ k : ℚ) : ℝ) := by
    intro d
    simp [Finsupp.prod]
  conv_rhs => rw [f.as_sum]
  simp only [laurent_coeff_linear_map, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hp, mul_comm (f.coeff d), ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem eval_map_rat_cast_binary (g : BinaryPolynomial_1) (x : Fin 2 → ℚ) :
    eval (fun i => (x i : ℝ)) (map (algebraMap ℚ ℝ) g) = (eval x g : ℝ) := by
  have h := aeval_algebraMap_apply (B := ℝ) x g
  rw [eval_map, ← aeval_def]
  simpa [Function.comp_def] using h

theorem int_pair_rat_cast_real (z : ℤ × ℤ) :
    (fun i => ((![(z.1 : ℚ), (z.2 : ℚ)] i : ℚ) : ℝ)) = ![(z.1 : ℝ), (z.2 : ℝ)] := by
  funext i
  fin_cases i <;> simp

def differential_polynomial_pair (p : FinitePadicDifferentialData) (k : ℕ) : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  polynomial_expression_bound_map_of_monomials (((p.a : ℝ) * p.d - p.b * p.c) * p.d) (((p.a : ℝ) * p.d - p.b * p.c) * (p.d * k - p.b))
    (-(((p.a : ℝ) * p.d - p.b * p.c) * p.c)) (((p.a : ℝ) * p.d - p.b * p.c) * (p.a - p.c * k))

theorem eval_transformed_grid_point (p : FinitePadicDifferentialData) (k x y : ℕ) :
    (fun i => eval ![(x : ℝ), (y : ℝ)] (differential_polynomial_pair p k i)) =
      ![((eq_zero_of_grid_vanishing p k x y).1 : ℝ), ((eq_zero_of_grid_vanishing p k x y).2 : ℝ)] := by
  funext i
  fin_cases i <;> simp [differential_polynomial_pair, eq_zero_of_grid_vanishing, padic_weight_transform] <;> ring

theorem eval_inverse_grid_transform (p : FinitePadicDifferentialData) (k : ℕ) (y : Fin 2 → ℝ) :
    (fun i => eval ![((p.a : ℝ) - k * p.c) * y 0 + ((p.b : ℝ) - k * p.d) * y 1,
      (p.c : ℝ) * y 0 + p.d * y 1] (differential_polynomial_pair p k i)) = y := by
  funext i
  fin_cases i <;> simp [differential_polynomial_pair]
  · linear_combination y 0 * det_mul_self_eq_one (R := ℝ) p
  · linear_combination y 1 * det_mul_self_eq_one (R := ℝ) p

theorem lar_100 (p : FinitePadicDifferentialData) (k : ℕ) (D : MvPolynomial (Fin 2) ℝ)
    (hD : ∀ x y : ℕ, eval ![((eq_zero_of_grid_vanishing p k x y).1 : ℝ), ((eq_zero_of_grid_vanishing p k x y).2 : ℝ)] D = 0) : D = 0 := by
  set E := aeval (differential_polynomial_pair p k) D with hE
  have h_loc_1940 : E = 0 := by
    set d := E.totalDegree
    refine eq_zero_of_eval_zero_at_prod_finset E
      ![(Finset.range (d + 1)).image (fun i : ℕ => (i : ℝ)),
        (Finset.range (d + 1)).image (fun j : ℕ => (j : ℝ))] ?_ ?_
    · intro i
      have hcard : ((Finset.range (d + 1)).image fun i : ℕ => (i : ℝ)).card = d + 1 := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      fin_cases i
      · have hle := degreeOf_le_totalDegree E 0
        simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        omega
      · have hle := degreeOf_le_totalDegree E 1
        simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        omega
    · intro x hx
      obtain ⟨i, -, hxi⟩ := Finset.mem_image.mp (hx 0)
      obtain ⟨j, -, hxj⟩ := Finset.mem_image.mp (hx 1)
      have hx' : x = ![(i : ℝ), (j : ℝ)] := by
        funext m
        fin_cases m
        · simpa using hxi.symm
        · simpa using hxj.symm
      rw [hx', hE, aeval_ternary_specialization, eval_transformed_grid_point]
      exact hD i j
  refine MvPolynomial.funext fun y => ?_
  rw [map_zero, ← eval_inverse_grid_transform p k y, ← aeval_ternary_specialization, ← hE, h_loc_1940, map_zero]

end ProjectivePolynomial_1

open ProjectivePolynomial_1 in
theorem polynomial_value_condition_holds : polynomial_value_condition_4 := by
  intro h_loc_2340 differential_condition s t f hst hf
  have hS := h_loc_2340 s t hst
  set S : Set (ℚ × ℚ) := {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector_1 s t} with h_loc_17124
  have h_loc_2313 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ↔ ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector_1 s t := by
    intro z
    simp only [h_loc_17124, Set.mem_ofPred_eq, Rat.cast_intCast]
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : ℝ) ≠ 0)
  set F := laurent_coeff_linear_map φ f with h_loc_13165
  have com_102 : ∀ z : ℤ × ℤ, ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector_1 s t →
      (val F z : ℝ) = eval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
    intro z hz
    obtain ⟨n, hn⟩ := hf.mapsTo hz
    simp only at hn
    rw [val, ev, h_loc_13165, eval_rational_projection, int_pair_rat_cast_real, ← hn, ← nsmul_one, map_nsmul, hφ, nsmul_one,
      nsmul_eq_mul, mul_one, Rat.cast_natCast]
  obtain ⟨P, eva_108, h_loc_14536⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P eva_108
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have h_loc_15038 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have h_inj_66 : f = map (algebraMap ℚ ℝ) F := by
    rw [← sub_eq_zero]
    refine lar_100 p k _ fun x y => ?_
    have hz := (h_loc_2313 _).1 ((h_loc_14536 _).2 ⟨p, hpP, rational_grid_point_mem h_loc_15038 x y⟩)
    have hm := eval_map_rat_cast_binary F ![((eq_zero_of_grid_vanishing p k x y).1 : ℚ), ((eq_zero_of_grid_vanishing p k x y).2 : ℚ)]
    rw [int_pair_rat_cast_real] at hm
    rw [map_sub, hm, ← com_102 _ hz, val, ev, sub_self]
  have h_loc_23764 : binary_value_condition F S := by
    refine ⟨fun z hz => ?_, fun z hz w hw hzw => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hf.mapsTo ((h_loc_2313 z).1 hz)
      refine ⟨n, ?_⟩
      have h := com_102 z ((h_loc_2313 z).1 hz)
      simp only at hn
      rw [← hn] at h
      exact_mod_cast h.symm
    · have h : eval ![(z.1 : ℝ), (z.2 : ℝ)] f = eval ![(w.1 : ℝ), (w.2 : ℝ)] f := by
        rw [← com_102 z ((h_loc_2313 z).1 hz), ← com_102 w ((h_loc_2313 w).1 hw), hzw]
      exact hf.injOn ((h_loc_2313 z).1 hz) ((h_loc_2313 w).1 hw) h
    · rintro y ⟨n, rfl⟩
      obtain ⟨z, hz, hn⟩ := hf.surjOn (Set.mem_range_self n)
      refine ⟨z, (h_loc_2313 z).2 hz, ?_⟩
      have h := com_102 z hz
      simp only at hn
      rw [hn] at h
      exact_mod_cast h
  have hm : (map (algebraMap ℚ ℝ) F).totalDegree = F.totalDegree := by
    simp [totalDegree, support_map_of_injective _ (algebraMap ℚ ℝ).injective]
  rw [h_inj_66, hm, differential_condition F S hS h_loc_23764]

end w_arith.Deduction_1.AnySector_1
