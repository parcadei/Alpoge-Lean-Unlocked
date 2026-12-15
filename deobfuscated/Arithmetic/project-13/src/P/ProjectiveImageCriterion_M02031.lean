import P.FieldValuedPoint_M74411

section

noncomputable section
namespace w_arith.V.AffineRatioCover
open AbcStatement_1 NumberField Height Real Module MvPolynomial

def generic_point_compatibility (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure SeparatingFormFamily (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  compact_product_measure_estimate : ℕ
  valuation_monomial_lt_comparison : ℕ
  exists_chart_for_parameter_fiber : Fin compact_product_measure_estimate → Fin (P.M + 1)
  s : Fin compact_product_measure_estimate → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin compact_product_measure_estimate → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with exists_chart_for_parameter_fiber t = b, generic_point_compatibility P b (r t * s t) = den
  c : Fin compact_product_measure_estimate → Fin N → Fin valuation_monomial_lt_comparison → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin compact_product_measure_estimate → Fin valuation_monomial_lt_comparison → Fin m → Fin P.n → P.K
  expand : ∀ t i, generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t) * (f i / P.x (exists_chart_for_parameter_fiber t) ^ k) =
    ∑ a, generic_point_compatibility P (exists_chart_for_parameter_fiber t) (c t i a) * ∏ l, P.der_117 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t * P.g j ^ n) * u t a l i = generic_point_compatibility P (exists_chart_for_parameter_fiber t) p ∧
    generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = generic_point_compatibility P (exists_chart_for_parameter_fiber t) p'

def log_residue_norm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

structure ProjectiveImageCriterion {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aeval_sum_eq_zero_iff_coeff : e 0 = 0
  coordinate_inl_eq_ratio : ∀ b, P.x b = ι (γ b) * z (e b)
  exists_theta_mem_mul_with_smul_identity : ∀ i, ∃ b, e b = i
  algebra_map_mem_of_abs_le_one : ∀ b c, ι c ∈ P.exists_chart_for_parameter_fiber b
  empty : ∀ j, P.g j = 1
  tangent_finrank_eq_trdeg_of_adjoin_eq_top : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.aev_100 j (z i.succ.castSucc) = if i = j then 1 else 0

end w_arith.V.AffineRatioCover
