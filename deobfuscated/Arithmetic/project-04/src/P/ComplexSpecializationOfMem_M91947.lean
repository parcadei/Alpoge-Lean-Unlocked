import P.SmoothHomogeneousPresentation_M33250

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K} {b : Fin (Y.M + 1)}
  {q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)}

theorem add_mem_local_ring {u w : K} (hu : u ∈ Y.localRing_1 b q) (hw : w ∈ Y.localRing_1 b q) :
    u + w ∈ Y.localRing_1 b q :=
  (chart_prime_subring Y b q).add_mem hu hw

theorem mul_mem_local_ring {u w : K} (hu : u ∈ Y.localRing_1 b q) (hw : w ∈ Y.localRing_1 b q) :
    u * w ∈ Y.localRing_1 b q :=
  (chart_prime_subring Y b q).mul_mem hu hw

theorem one_mem_local_ring : (1 : K) ∈ Y.localRing_1 b q :=
  (chart_prime_subring Y b q).one_mem

theorem zero_mem_local_ring : (0 : K) ∈ Y.localRing_1 b q :=
  (chart_prime_subring Y b q).zero_mem

theorem sum_mem_local_ring {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing_1 b q) :
    ∑ i ∈ s, f i ∈ Y.localRing_1 b q :=
  (chart_prime_subring Y b q).sum_mem hf

theorem prod_mem_local_ring_1 {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing_1 b q) :
    ∏ i ∈ s, f i ∈ Y.localRing_1 b q :=
  (chart_prime_subring Y b q).prod_mem hf

theorem pow_mem_local_ring {u : K} (hu : u ∈ Y.localRing_1 b q) (m : ℕ) : u ^ m ∈ Y.localRing_1 b q :=
  (chart_prime_subring Y b q).pow_mem hu m

open Classical in
def complex_specialization (ψ : chart_prime_subring Y b q →+* ℂ) (w : K) : ℂ :=
  if h : w ∈ Y.localRing_1 b q then ψ ⟨w, h⟩ else 0

variable (ψ : chart_prime_subring Y b q →+* ℂ)

theorem complex_specialization_of_mem {w : K} (h : w ∈ Y.localRing_1 b q) : complex_specialization ψ w = ψ ⟨w, h⟩ := by
  classical
  simp only [complex_specialization]
  exact dite_eq_left h

theorem complex_specialization_add {u w : K} (hu : u ∈ Y.localRing_1 b q) (hw : w ∈ Y.localRing_1 b q) :
    complex_specialization ψ (u + w) = complex_specialization ψ u + complex_specialization ψ w := by
  rw [complex_specialization_of_mem ψ (add_mem_local_ring hu hw), complex_specialization_of_mem ψ hu, complex_specialization_of_mem ψ hw, ← map_add]
  rfl

theorem complex_specialization_mul {u w : K} (hu : u ∈ Y.localRing_1 b q) (hw : w ∈ Y.localRing_1 b q) :
    complex_specialization ψ (u * w) = complex_specialization ψ u * complex_specialization ψ w := by
  rw [complex_specialization_of_mem ψ (mul_mem_local_ring hu hw), complex_specialization_of_mem ψ hu, complex_specialization_of_mem ψ hw, ← map_mul]
  rfl

theorem complex_specialization_one : complex_specialization ψ 1 = 1 := by
  rw [complex_specialization_of_mem ψ one_mem_local_ring, ← map_one ψ]
  rfl

theorem complex_specialization_zero : complex_specialization ψ 0 = 0 := by
  rw [complex_specialization_of_mem ψ zero_mem_local_ring, ← map_zero ψ]
  rfl

theorem complex_specialization_sum {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing_1 b q) :
    complex_specialization ψ (∑ i ∈ s, f i) = ∑ i ∈ s, complex_specialization ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using complex_specialization_zero ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.localRing_1 b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hj, Finset.sum_insert hj,
      complex_specialization_add ψ (hf j (Finset.mem_insert_self j s)) (sum_mem_local_ring s hs), ih hs]

theorem specialization_prod {ι : Type} (s : Finset ι) {f : ι → K} (hf : ∀ i ∈ s, f i ∈ Y.localRing_1 b q) :
    complex_specialization ψ (∏ i ∈ s, f i) = ∏ i ∈ s, complex_specialization ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using complex_specialization_one ψ
  | insert j s hj ih =>
    have hs : ∀ i ∈ s, f i ∈ Y.localRing_1 b q := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj,
      complex_specialization_mul ψ (hf j (Finset.mem_insert_self j s)) (prod_mem_local_ring_1 s hs), ih hs]

theorem specialization_pow {u : K} (hu : u ∈ Y.localRing_1 b q) (m : ℕ) :
    complex_specialization ψ (u ^ m) = complex_specialization ψ u ^ m := by
  rw [complex_specialization_of_mem ψ (pow_mem_local_ring hu m), complex_specialization_of_mem ψ hu, ← map_pow]
  rfl

theorem complex_specialization_eq [Algebra k ℂ] {φ : Y.exists_chart_for_parameter_fiber b →ₐ[k] ℂ}
    (hψ : ∀ w : Y.exists_chart_for_parameter_fiber b, ψ ⟨w, mem_local_ring_of_mem_chart Y b q w.2⟩ = φ w) (w : Y.exists_chart_for_parameter_fiber b) :
    complex_specialization ψ w = φ w := by
  rw [complex_specialization_of_mem ψ (mem_local_ring_of_mem_chart Y b q w.2), hψ]

def evaluation_linear_map (y : K) : polynomial_data_5 k K →ₗ[K] K where
  toFun w := polynomial_value_at w y
  map_add' u w := by
    simp only [polynomial_value_at, Prod.fst_add, Prod.snd_add, Derivation.add_apply]
    ring
  map_smul' c w := by
    simp only [polynomial_value_at, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem polynomial_eval_eq_value_at (y : K) (w : polynomial_data_5 k K) : evaluation_linear_map y w = polynomial_value_at w y := rfl

theorem derivation_chart_criterion {J : Submodule (Y.exists_chart_for_parameter_fiber b) K} {w : polynomial_data_5 k K} :
    w ∈ chart_submodule_1 Y b J ↔ (∀ a ∈ Y.exists_chart_for_parameter_fiber b, w.1 a ∈ Y.exists_chart_for_parameter_fiber b) ∧ (∀ h ∈ J, w.1 h ∈ J) ∧
      w.2 + w.1 (Y.x b) / Y.x b ∈ Y.exists_chart_for_parameter_fiber b :=
  Iff.rfl

theorem mem_dual_lattice_iff {N : Submodule (Y.exists_chart_for_parameter_fiber b) (polynomial_data_5 k K)}
    {ω : Module.Dual K (polynomial_data_5 k K)} : ω ∈ polynomial_dual_submodule Y b N ↔ ∀ w ∈ N, ω w ∈ Y.exists_chart_for_parameter_fiber b :=
  Iff.rfl

theorem coordinate_ratio_mem_chart {J : Submodule (Y.exists_chart_for_parameter_fiber b) K} {w : polynomial_data_5 k K}
    (hw : w ∈ chart_submodule_1 Y b J) (l : Fin (Y.M + 1)) : polynomial_value_at w (Y.x l) / Y.x b ∈ Y.exists_chart_for_parameter_fiber b := by
  obtain ⟨h1, -, h3⟩ := derivation_chart_criterion.mp hw
  have hb := Y.x_ne b
  have key : polynomial_value_at w (Y.x l) / Y.x b =
      w.1 (Y.x l / Y.x b) + Y.x l / Y.x b * (w.2 + w.1 (Y.x b) / Y.x b) := by
    rw [Derivation.leibniz_div]
    simp only [polynomial_value_at, smul_eq_mul]
    field_simp
    ring
  rw [key]
  exact add_mem (h1 _ (div_coordinate_mem_chart_1 Y b l)) (mul_mem (div_coordinate_mem_chart_1 Y b l) h3)

theorem exists_chart_linear_combination {s : ℕ} {f : Fin s → K} {u : K}
    (hu : u ∈ Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range f)) :
    ∃ r : Fin s → Y.exists_chart_for_parameter_fiber b, u = ∑ j, (r j : K) * f j := by
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (Y.exists_chart_for_parameter_fiber b)).mp hu
  exact ⟨r, by rw [← hr]; rfl⟩

theorem specialization_eq_zero_of_mem_span {s : ℕ} {f : Fin s → K} (hf : ∀ j, f j ∈ Y.exists_chart_for_parameter_fiber b)
    (h0 : ∀ j, complex_specialization ψ (f j) = 0) {u : K} (hu : u ∈ Submodule.span (Y.exists_chart_for_parameter_fiber b) (Set.range f)) :
    complex_specialization ψ u = 0 := by
  obtain ⟨r, rfl⟩ := exists_chart_linear_combination hu
  have hm : ∀ j, (r j : K) ∈ Y.localRing_1 b q := fun j => mem_local_ring_of_mem_chart Y b q (r j).2
  have hf' : ∀ j, f j ∈ Y.localRing_1 b q := fun j => mem_local_ring_of_mem_chart Y b q (hf j)
  rw [complex_specialization_sum ψ _ fun j _ => mul_mem_local_ring (hm j) (hf' j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [complex_specialization_mul ψ (hm j) (hf' j), h0 j, mul_zero]

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
