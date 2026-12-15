module
public import P.ExistsChartForParameterFiber_M65254
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.FiniteType

@[expose] public section

noncomputable section

namespace w_arith.number_field_valuation_condition_1

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem div_coordinate_mem_chart_1 (y : ι → K) (a c : ι) : y a / y c ∈ exists_chart_for_parameter_fiber B y c := by
  exact Algebra.subset_adjoin (Set.mem_range_self a)

theorem local_cutoff_mul_mem {y : ι → K} {m n : ℕ} {s t : K} (hs : s ∈ local_sq_error_cutoff_estimate B y m) (ht : t ∈ local_sq_error_cutoff_estimate B y n) :
    s * t ∈ local_sq_error_cutoff_estimate B y (m + n) := by
  unfold local_sq_error_cutoff_estimate
  rw [pow_add]
  exact Submodule.mul_mem_mul hs ht

theorem coordinate_pow_mem (y : ι → K) (c : ι) (m : ℕ) : y c ^ m ∈ local_sq_error_cutoff_estimate B y m := by
  exact Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self c)) m

theorem coordinate_mem_degree_one (y : ι → K) (a : ι) : y a ∈ local_sq_error_cutoff_estimate B y 1 := by
  unfold local_sq_error_cutoff_estimate
  rw [pow_one]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem div_coordinate_mem_chart {y : ι → K} {s : K} (hs : s ∈ Submodule.span B (Set.range y)) (c : ι) :
    s / y c ∈ exists_chart_for_parameter_fiber B y c := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact div_coordinate_mem_chart_1 y a c
  | zero => simp
  | add x z _ _ hx hz =>
    rw [add_div]
    exact add_mem hx hz
  | smul r x _ hx =>
    rw [smul_div_assoc]
    exact Subalgebra.smul_mem _ hx r

theorem normalized_aeval_mem_chart_1 {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ local_sq_error_cutoff_estimate B y m) (c : ι) :
    s / y c ^ m ∈ exists_chart_for_parameter_fiber B y c := by
  unfold local_sq_error_cutoff_estimate at hs
  induction hs using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [pow_zero, div_one]
    exact Subalgebra.algebraMap_mem _ r
  | add x z i _ _ hx hz =>
    rw [add_div]
    exact add_mem hx hz
  | mem_mul s hs i x _ hx =>
    show s * x / y c ^ (i + 1) ∈ _
    rw [pow_succ', mul_div_mul_comm]
    exact mul_mem (div_coordinate_mem_chart hs c) hx

theorem eventually_mul_pow_mem {y : ι → K} (hy : ∀ a, y a ≠ 0) {c : ι} {t : K} (ht : t ∈ exists_chart_for_parameter_fiber B y c) :
    ∃ N : ℕ, ∀ m, N ≤ m → t * y c ^ m ∈ local_sq_error_cutoff_estimate B y m := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨1, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ (hy c), add_comm]
    exact local_cutoff_mul_mem (coordinate_mem_degree_one y a) (coordinate_pow_mem y c k)
  | algebraMap r =>
    refine ⟨0, fun m _ => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ r (coordinate_pow_mem y c m)
  | add x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨max N N', fun m hm => ?_⟩
    rw [add_mul]
    exact add_mem (hN m (le_of_max_le_left hm)) (hN' m (le_of_max_le_right hm))
  | mul x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨N + N', fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N N') hm)
    have h : x * z * y c ^ (N + k) = x * y c ^ N * (z * y c ^ k) := by ring
    rw [h]
    exact local_cutoff_mul_mem (hN N le_rfl) (hN' k (by omega))

theorem eventually_mul_pow_mem_ideal_component {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {c : ι} {t : K}
    (ht : t ∈ I • (exists_chart_for_parameter_fiber B y c).toSubmodule) : ∃ N : ℕ, ∀ m, N ≤ m → t * y c ^ m ∈ I • local_sq_error_cutoff_estimate B y m := by
  refine Submodule.smul_induction_on ht (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨N, hN⟩ := eventually_mul_pow_mem hy ((Subalgebra.mem_toSubmodule _).1 hs)
    refine ⟨N, fun m hm => ?_⟩
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (hN m hm)
  · obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨max N N', fun m hm => ?_⟩
    rw [add_mul]
    exact add_mem (hN m (le_of_max_le_left hm)) (hN' m (le_of_max_le_right hm))

theorem fg_local_cutoff_ideal [Finite ι] (y : ι → K) (m : ℕ) : (local_sq_error_cutoff_estimate B y m).FG := by
  exact Submodule.FG.pow (Submodule.fg_span (Set.finite_range y)) m

instance chart_finite_type [Finite ι] (y : ι → K) (c : ι) : Algebra.FiniteType B (exists_chart_for_parameter_fiber B y c) := by
  refine ⟨(Subalgebra.fg_top _).2 ?_⟩
  exact Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩

theorem prod_pow_mem_graded_piece (y : ι → K) (e : ι → ℕ) (s : Finset ι) :
    ∏ i ∈ s, y i ^ e i ∈ local_sq_error_cutoff_estimate B y (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    unfold local_sq_error_cutoff_estimate
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact local_cutoff_mul_mem (coordinate_pow_mem y a (e a)) ih

theorem exists_homogeneous_linear_representative {y : ι → K} {s : K}
    (hs : s ∈ Submodule.span B (Set.range y)) :
    ∃ H : MvPolynomial ι B, H.IsHomogeneous 1 ∧ aeval y H = s := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨X a, isHomogeneous_X _ a, aeval_X _ _⟩
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, map_zero _⟩
  | add x z _ _ hx hz =>
    obtain ⟨G, hG, rfl⟩ := hx
    obtain ⟨H, hH, rfl⟩ := hz
    exact ⟨G + H, hG.add hH, map_add _ _ _⟩
  | smul r x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨C r * G, hG.C_mul r, by rw [map_mul, aeval_C, Algebra.smul_def]⟩

theorem cutoff_iff_coeff_degree {y : ι → K} {m : ℕ} {s : K} :
    s ∈ local_sq_error_cutoff_estimate B y m ↔ ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ aeval y G = s := by
  constructor
  · intro hs
    unfold local_sq_error_cutoff_estimate at hs
    induction hs using Submodule.pow_induction_on_left' with
    | algebraMap r => exact ⟨C r, isHomogeneous_C _ r, aeval_C _ _⟩
    | add x z i _ _ hx hz =>
      obtain ⟨G, hG, rfl⟩ := hx
      obtain ⟨H, hH, rfl⟩ := hz
      exact ⟨G + H, hG.add hH, map_add _ _ _⟩
    | mem_mul s hs i x _ hx =>
      obtain ⟨G, hG, rfl⟩ := hx
      obtain ⟨H, hH, rfl⟩ := exists_homogeneous_linear_representative hs
      refine ⟨H * G, ?_, map_mul _ _ _⟩
      convert hH.mul hG using 1
      omega
  · rintro ⟨G, hG, rfl⟩
    classical
    rw [G.as_sum, map_sum]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [aeval_monomial, ← Algebra.smul_def, hG.degree_eq_sum_deg_support hd]
    exact Submodule.smul_mem _ _ (prod_pow_mem_graded_piece y d d.support)

theorem eventually_ratio_pow_mul_mem_chart_1 {y : ι → K} (hy : ∀ a, y a ≠ 0) {c c' : ι} {t : K}
    (ht : t ∈ exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c') :
    ∃ N : ℕ, ∀ n, N ≤ n → (y c' / y c) ^ n * t ∈ exists_chart_for_parameter_fiber B y c := by
  have hu : y c' / y c ∈ exists_chart_for_parameter_fiber B y c := div_coordinate_mem_chart_1 y c' c
  simp only [exists_chart_for_parameter_fiber, ← Algebra.adjoin_union] at ht
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨0, fun n _ => mul_mem (pow_mem hu n) (div_coordinate_mem_chart_1 y a c)⟩
    · refine ⟨1, fun n hn => ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h : (y c' / y c) ^ (k + 1) * (y a / y c') = (y c' / y c) ^ k * (y a / y c) := by
        rw [pow_succ, mul_assoc]
        congr 1
        field_simp [hy c, hy c']
      rw [h]
      exact mul_mem (pow_mem hu k) (div_coordinate_mem_chart_1 y a c)
  | algebraMap r => exact ⟨0, fun n _ => mul_mem (pow_mem hu n) (Subalgebra.algebraMap_mem _ r)⟩
  | add x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨max N N', fun n hn => ?_⟩
    rw [mul_add]
    exact add_mem (hN n (le_of_max_le_left hn)) (hN' n (le_of_max_le_right hn))
  | mul x z _ _ hx hz =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨N + N', fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N N') hn)
    have h : (y c' / y c) ^ (N + k) * (x * z) = (y c' / y c) ^ N * x * ((y c' / y c) ^ k * z) := by
      ring
    rw [h]
    exact mul_mem (hN N le_rfl) (hN' k (by omega))

theorem exists_pow_mul_mem_chart {y : ι → K} (hy : ∀ a, y a ≠ 0) {c c' : ι} {t : K}
    (ht : t ∈ exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c') : ∃ N : ℕ, (y c' / y c) ^ N * t ∈ exists_chart_for_parameter_fiber B y c := by
  obtain ⟨N, hN⟩ := eventually_ratio_pow_mul_mem_chart_1 hy ht
  exact ⟨N, hN N le_rfl⟩

theorem exists_pow_mul_mem_ideal_chart {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {c c' : ι} {t : K}
    (ht : t ∈ I • (exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c').toSubmodule) :
    ∃ N : ℕ, (y c' / y c) ^ N * t ∈ I • (exists_chart_for_parameter_fiber B y c).toSubmodule := by
  suffices ∃ N : ℕ, ∀ n, N ≤ n → (y c' / y c) ^ n * t ∈ I • (exists_chart_for_parameter_fiber B y c).toSubmodule by
    obtain ⟨N, hN⟩ := this
    exact ⟨N, hN N le_rfl⟩
  refine Submodule.smul_induction_on ht (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨N, hN⟩ := eventually_ratio_pow_mul_mem_chart_1 hy ((Subalgebra.mem_toSubmodule _).1 hs)
    refine ⟨N, fun n hn => ?_⟩
    rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (hN n hn)
  · obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hz
    refine ⟨max N N', fun n hn => ?_⟩
    rw [mul_add]
    exact add_mem (hN n (le_of_max_le_left hn)) (hN' n (le_of_max_le_right hn))

theorem nonzero_coordinate_comparison {y : ι → K} (hy : ∀ a, y a ≠ 0) (c c' : ι) :
    letI := (Subalgebra.inclusion (le_sup_left : exists_chart_for_parameter_fiber B y c ≤ exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c')).toAlgebra
    IsLocalization.Away (⟨y c' / y c, div_coordinate_mem_chart_1 y c' c⟩ : exists_chart_for_parameter_fiber B y c) ↥(exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c') := by
  let := (Subalgebra.inclusion (le_sup_left : exists_chart_for_parameter_fiber B y c ≤ exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c')).toAlgebra
  have hunit : IsUnit (algebraMap (exists_chart_for_parameter_fiber B y c) ↥(exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c')
      ⟨y c' / y c, div_coordinate_mem_chart_1 y c' c⟩) :=
    isUnit_iff_exists_inv.2 ⟨⟨y c / y c',
      (le_sup_right : exists_chart_for_parameter_fiber B y c' ≤ exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c') (div_coordinate_mem_chart_1 y c c')⟩,
      Subtype.ext (show y c' / y c * (y c / y c') = 1 by field_simp [hy c, hy c'])⟩
  refine ⟨⟨?_, fun z => ?_, fun {a b} h => ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    have h := hunit.pow n
    rw [← map_pow] at h
    exact h
  · obtain ⟨N, hN⟩ := exists_pow_mul_mem_chart hy z.2
    refine ⟨(⟨_, hN⟩, ⟨_, N, rfl⟩), Subtype.ext ?_⟩
    show (z : K) * (y c' / y c) ^ N = (y c' / y c) ^ N * z
    ring
  · exact ⟨1, by rw [Subalgebra.inclusion_injective _ h]⟩

theorem mem_smul_submodule_iff_mem_map (A : Subalgebra B K) (I : Ideal B) (t : A) :
    (t : K) ∈ I • A.toSubmodule ↔ t ∈ I.map (algebraMap B A) := by
  have h : A.toSubmodule = (⊤ : Submodule B A).map A.val.toLinearMap := by
    ext x
    simp
  rw [h, ← Submodule.map_smul'', Submodule.mem_map, Ideal.smul_top_eq_map]
  constructor
  · rintro ⟨x, hx, hxt⟩
    obtain rfl : x = t := Subtype.ext hxt
    exact hx
  · intro ht
    exact ⟨t, ht, rfl⟩

end w_arith.number_field_valuation_condition_1
