import Mathlib

set_option autoImplicit false

noncomputable section
namespace finite_scale_index.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

abbrev ad (x : G) : End ℝ G := LieAlgebra.ad ℝ G x
def ev (h : G) (c : ℝ) : Submodule ℝ G := (ad h).eigenspace c
theorem mem_matrix_space_eval {h x : G} {c : ℝ} : x ∈ ev h c ↔ ⁅h, x⁆ = c • x := End.mem_eigenspace_iff
def complex_weight_condition_1 (h : G) : Prop := ⨆ c, ev h c = ⊤
def matrix_transform_compatible (h : G) (S : Submodule ℝ G) : Prop := ∀ x ∈ S, ⁅h, x⁆ ∈ S
def exists_common_valuation_denominator (S : Submodule ℝ G) : Submodule ℝ G := ⨅ s ∈ S, LinearMap.ker (ad s)
def associated_submodule_1 (S : Submodule ℝ G) : Submodule ℝ G := ⨆ s ∈ S, LinearMap.range (ad s)
theorem mem_matrix_centralizer_iff {S : Submodule ℝ G} {x : G} : x ∈ exists_common_valuation_denominator S ↔ ∀ s ∈ S, ⁅s, x⁆ = 0 := by simp [exists_common_valuation_denominator]

theorem lie_eigenvalue_add {h x y : G} {a b : ℝ} (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) : ⁅h, ⁅x, y⁆⁆ = (a + b) • ⁅x, y⁆ := by
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, add_smul]
theorem transform_compatible_of_bracket_zero {h h' : G} (e : ⁅h', h⁆ = 0) (c : ℝ) : matrix_transform_compatible h (ev h' c) := fun x hx =>
  mem_matrix_space_eval.2 (by simpa using lie_eigenvalue_add (e.trans (zero_smul ℝ h).symm) (mem_matrix_space_eval.1 hx))
theorem matrix_transform_compatible.log_quadratic_bound {h : G} {S T : Submodule ℝ G} (a : matrix_transform_compatible h S) (b : matrix_transform_compatible h T) : matrix_transform_compatible h (S ⊓ T) :=
  fun x hx => ⟨a x hx.1, b x hx.2⟩
theorem matrix_transform_compatible_isup {h : G} {κ : Type} {S : κ → Submodule ℝ G} (a : ∀ i, matrix_transform_compatible h (S i)) : matrix_transform_compatible h (⨆ i, S i) := fun _ hx =>
  (iSup_le fun c x hx => mem_iSup_of_mem c (a c x hx) : _ ≤ (⨆ i, S i).comap (ad h)) hx
theorem lie_eigenvalue_unique {h x : G} {a b : ℝ} (x0 : x ≠ 0) (ha : ⁅h, x⁆ = a • x) (hb : ⁅h, x⁆ = b • x) : a = b :=
  smul_left_injective ℝ x0 (ha.symm.trans hb)

theorem affine_chart_of_stalk_condition {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} (h : ∑ i, |m i| ≤ 2) (z : ∀ i, ∃ k : ℤ, m i = k) :
    (∀ j, m j = 0) ∨ ∃ (a b : ι) (σ τ : ℝ), (σ = 1 ∨ σ = -1) ∧ (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + if j = b then τ else 0) ∧
      (∀ s : Finset ι, ∑ i ∈ s, m i = (if a ∈ s then σ else 0) + if b ∈ s then τ else 0) ∧
      ∀ l : ι → ℝ, ∑ i, l i * m i = l a * σ + l b * τ := by
  have st : ∀ m : ι → ℝ, (∀ i, ∃ k : ℤ, m i = k) → (∀ j, m j = 0) ∨ ∃ (a : ι) (σ : ℝ) (m' : ι → ℝ), (σ = 1 ∨ σ = -1) ∧
      (∀ j, m j = (if j = a then σ else 0) + m' j) ∧ ∑ i, |m i| = 1 + ∑ i, |m' i| ∧ ∀ i, ∃ k : ℤ, m' i = k := fun m z => by
    refine or_iff_not_imp_left.2 fun n => ?_
    obtain ⟨a, ha⟩ := not_forall.1 n
    obtain ⟨k, hk⟩ := z a
    obtain ⟨σ, s1, s2⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ |k| = 1 + |k - σ| := by
      have : k ≠ 0 := fun e => ha (by simp [hk, e])
      rcases this.lt_or_gt with e | e
      · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg e, abs_of_nonpos (by omega)]; ring⟩
      · exact ⟨1, Or.inl rfl, by rw [abs_of_pos e, abs_of_nonneg (by omega)]; ring⟩
    refine ⟨a, σ, Function.update m a (k - σ : ℤ), by exact_mod_cast s1, fun j => ?_, ?_, fun i => ?_⟩
    · by_cases e : j = a <;> simp [e, hk]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← add_assoc,
        Function.update_self, hk]
      congr 1
      · exact_mod_cast s2
      · exact Finset.sum_congr rfl fun j e => by rw [Function.update_of_ne (Finset.ne_of_mem_erase e)]
    · rw [Function.update_apply]
      split_ifs
      exacts [⟨_, rfl⟩, z i]
  refine (st m z).imp_right fun ⟨a, σ, m', s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ => ?_
  obtain ⟨b, τ, t1, t2⟩ : ∃ (b : ι) (τ : ℝ), (τ = 0 ∨ τ = 1 ∨ τ = -1) ∧ ∀ j, m' j = if j = b then τ else 0 := by
    rcases st m' determinant_product_equations_of_pos with e | ⟨b, τ, m'', t1, t2, matrix_submodule_bound_combined, -⟩
    · exact ⟨a, 0, Or.inl rfl, by simpa using e⟩
    · refine ⟨b, τ, Or.inr t1, fun j => ?_⟩
      have := Finset.single_le_sum (f := fun i => |m'' i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      rw [t2, abs_nonpos_iff.1 (by linarith : |m'' j| ≤ 0), add_zero]
  simp only [t2] at s2
  exact ⟨a, b, σ, τ, s1, t1, s2, fun s => by simp [s2, Finset.sum_add_distrib],
    fun l => by simp [s2, mul_add, Finset.sum_add_distrib]⟩

variable [FiniteDimensional ℝ G]
theorem coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {h : G} {S P : Submodule ℝ G} (d : complex_weight_condition_1 h) (s : matrix_transform_compatible h S) (H : ∀ (c : ℝ), ∀ x ∈ S, ⁅h, x⁆ = c • x → x ∈ P) :
    S ≤ P := (Submodule.eq_iSup_inf_genEigenspace (f := ad h) 1 s d).le.trans
  (iSup_le fun c x hx => H c x hx.1 (mem_matrix_space_eval.1 hx.2))

def transfer_derivation_bounds {ι : Type} (e f : ι → G) (i : ι) : G := (-4 : ℝ) • ⁅e i, f i⁆
structure DifferentialGeneratingSystem {ι : Type} [Fintype ι] (e f : ι → G) : Prop where
  eval_product_coeff_relation : ∀ i j, ⁅e i, e j⁆ = 0
  admissible_weight_valuation_bound_1 : ∀ i j, ⁅f i, f j⁆ = 0
  lie_generators_eq_smul : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0
  he : ∀ i, ⁅transfer_derivation_bounds e f i, e i⁆ = (2 : ℝ) • e i
  hf : ∀ i, ⁅transfer_derivation_bounds e f i, f i⁆ = (-2 : ℝ) • f i
  bracket_eq_zero_of_fixed_by_pow : ∀ i, complex_weight_condition_1 (transfer_derivation_bounds e f i)
  wt : ∀ (m : ι → ℝ) (x : G), x ≠ 0 → (∀ i, ⁅transfer_derivation_bounds e f i, x⁆ = m i • x) → ∑ i, |m i| ≤ 2 ∧ ∀ i, ∃ k : ℤ, m i = k

omit [FiniteDimensional ℝ G] in
theorem bracket_eq_zero_of_generators {ι : Type} {e f : ι → G} {i : ι} {x : G} (a : ⁅e i, x⁆ = 0) (b : ⁅f i, x⁆ = 0) : ⁅transfer_derivation_bounds e f i, x⁆ = 0 := by
  simp [transfer_derivation_bounds, a, b]

namespace DifferentialGeneratingSystem
variable {ι : Type} [Fintype ι] [DecidableEq ι] {e f : ι → G} (F : DifferentialGeneratingSystem e f)
def analytic_sequence_of_auxiliary_hypotheses (e f : ι → G) (s : Finset ι) : G := ∑ i ∈ s, transfer_derivation_bounds e f i
def power_series_lift_of_generators (e f : ι → G) (l : ι → ℝ) : G := ∑ i, l i • transfer_derivation_bounds e f i
section
omit [FiniteDimensional ℝ G] [DecidableEq ι]
omit [Fintype ι] in
theorem bracket_sum_eq_weight_sum_smul {m : ι → ℝ} {x : G} (h : ∀ i, ⁅transfer_derivation_bounds e f i, x⁆ = m i • x) (s : Finset ι) :
    ⁅analytic_sequence_of_auxiliary_hypotheses e f s, x⁆ = (∑ i ∈ s, m i) • x := by simp [analytic_sequence_of_auxiliary_hypotheses, sum_lie, h, Finset.sum_smul]
theorem lie_sum_of_common_eigenvector {m : ι → ℝ} {x : G} (h : ∀ i, ⁅transfer_derivation_bounds e f i, x⁆ = m i • x) (l : ι → ℝ) :
    ⁅power_series_lift_of_generators e f l, x⁆ = (∑ i, l i * m i) • x := by simp [power_series_lift_of_generators, sum_lie, h, Finset.sum_smul, mul_smul]
include F
theorem lie_bracket_eq_zero_of_ne {i j : ι} (n : i ≠ j) : ⁅transfer_derivation_bounds e f i, e j⁆ = 0 :=
  bracket_eq_zero_of_generators (F.eval_product_coeff_relation i j) (by rw [← lie_skew, F.lie_generators_eq_smul j i n.symm, neg_zero])
theorem hf' {i j : ι} (n : i ≠ j) : ⁅transfer_derivation_bounds e f i, f j⁆ = 0 := bracket_eq_zero_of_generators (F.lie_generators_eq_smul i j n) (F.admissible_weight_valuation_bound_1 i j)
theorem adjoint_commutator_estimate (i j : ι) : ⁅transfer_derivation_bounds e f i, transfer_derivation_bounds e f j⁆ = 0 := by
  by_cases n : i = j
  · rw [n, lie_self]
  · conv_lhs => rw [transfer_derivation_bounds.eq_1 e f j, lie_smul, leibniz_lie, F.lie_bracket_eq_zero_of_ne n, F.hf' n]
    simp
theorem lie_derivation_eq_zero (s : Finset ι) (j : ι) : ⁅analytic_sequence_of_auxiliary_hypotheses e f s, transfer_derivation_bounds e f j⁆ = 0 := by simp [analytic_sequence_of_auxiliary_hypotheses, sum_lie, F.adjoint_commutator_estimate]
theorem lie_lift_transfer_eq_zero (l : ι → ℝ) (j : ι) : ⁅power_series_lift_of_generators e f l, transfer_derivation_bounds e f j⁆ = 0 := by simp [power_series_lift_of_generators, sum_lie, F.adjoint_commutator_estimate]
end
include F

theorem algebraic_independent_of_adjoin_eq_top {S P : Submodule ℝ G} (st : ∀ i, matrix_transform_compatible (transfer_derivation_bounds e f i) S)
    (H : ∀ m : ι → ℝ, ∀ x ∈ S, x ≠ 0 → (∀ i, ⁅transfer_derivation_bounds e f i, x⁆ = m i • x) → x ∈ P) : S ≤ P := by
  have : ∀ (s : Finset ι) (S : Submodule ℝ G), (∀ i, matrix_transform_compatible (transfer_derivation_bounds e f i) S) →
      (∀ m : ι → ℝ, ∀ x ∈ S, (∀ i ∈ s, ⁅transfer_derivation_bounds e f i, x⁆ = m i • x) → x ∈ P) → S ≤ P := fun s => by
    induction s using Finset.induction_on with
    | empty => exact fun S _ H x hx => H 0 x hx (by simp)
    | insert i s _ ih =>
      refine fun S st H => coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero (F.bracket_eq_zero_of_fixed_by_pow i) (st i) fun c x a b => ih (S ⊓ ev (transfer_derivation_bounds e f i) c)
        (fun j => (st j).log_quadratic_bound (transform_compatible_of_bracket_zero (F.adjoint_commutator_estimate i j) c)) (fun m y hy hm => H (Function.update m i c) y hy.1 fun j hj => ?_)
        ⟨a, mem_matrix_space_eval.2 b⟩
      rw [Function.update_apply]
      split_ifs with k
      · exact k ▸ mem_matrix_space_eval.1 hy.2
      · exact hm j ((Finset.mem_insert.1 hj).resolve_left k)
  exact this Finset.univ S st fun m x a b => (eq_or_ne x 0).elim (· ▸ P.zero_mem) fun n => H m x a n fun i =>
    b i (Finset.mem_univ i)

theorem exi_138 {s : Finset ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅analytic_sequence_of_auxiliary_hypotheses e f s, x⁆ = c • x) : x = 0 :=
  F.algebraic_independent_of_adjoin_eq_top (P := ⊥) (fun i => transform_compatible_of_bracket_zero (F.lie_derivation_eq_zero s i) c) (fun m x a n b => absurd ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans (F.wt m x n b).1))
    (lie_eigenvalue_unique n (mem_matrix_space_eval.1 a) (bracket_sum_eq_weight_sum_smul b s) ▸ not_le.2 hc)) (mem_matrix_space_eval.2 h)

theorem mem_iff_ad_vanishes {i : ι} {c : ℝ} (hc : 2 < |c|) {x : G} (h : ⁅transfer_derivation_bounds e f i, x⁆ = c • x) : x = 0 :=
  F.exi_138 (s := {i}) hc (by rwa [analytic_sequence_of_auxiliary_hypotheses, Finset.sum_singleton])

theorem exists_common_exceptional_integer {s : Finset ι} {c : ℝ} (hc : c = 2 ∨ c = -2) {x : G} (h : ⁅analytic_sequence_of_auxiliary_hypotheses e f s, x⁆ = c • x) {j : ι} (n : j ∉ s) :
    ⁅transfer_derivation_bounds e f j, x⁆ = 0 := F.algebraic_independent_of_adjoin_eq_top (P := LinearMap.ker (ad (transfer_derivation_bounds e f j))) (fun i => transform_compatible_of_bracket_zero (F.lie_derivation_eq_zero s i) c)
  (fun m x a n0 b => by
    have k := lie_eigenvalue_unique n0 (mem_matrix_space_eval.1 a) (bracket_sum_eq_weight_sum_smul b s)
    have : m j = 0 := by
      rcases affine_chart_of_stalk_condition (F.wt m x n0 b).1 (F.wt m x n0 b).2 with z | ⟨a, b, σ, τ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩
      · exact z j
      · rw [determinant_product_equations_of_pos] at k
        grind
    exact (b j).trans (by rw [this, zero_smul])) (mem_matrix_space_eval.2 h)

theorem mono {s t : Finset ι} (h : s ⊆ t) : ev (analytic_sequence_of_auxiliary_hypotheses e f s) 2 ≤ ev (analytic_sequence_of_auxiliary_hypotheses e f t) 2 := fun x hx => mem_matrix_space_eval.2 (by
  rw [analytic_sequence_of_auxiliary_hypotheses, ← Finset.sum_sdiff h, add_lie, sum_lie, Finset.sum_eq_zero fun j n =>
    F.exists_common_exceptional_integer (Or.inl rfl) (mem_matrix_space_eval.1 hx) (Finset.mem_sdiff.1 n).2, zero_add]
  exact mem_matrix_space_eval.1 hx)

theorem auxiliary_sequence_condition (s : Finset ι) : complex_weight_condition_1 (analytic_sequence_of_auxiliary_hypotheses e f s) := top_le_iff.1 (F.algebraic_independent_of_adjoin_eq_top (fun _ _ _ => trivial) fun m _ _ _ b =>
  mem_iSup_of_mem (∑ i ∈ s, m i) (mem_matrix_space_eval.2 (bracket_sum_eq_weight_sum_smul b s)))

theorem trace_span_of_paired_scalars {l : ι → ℝ} (analytic_at_of_local_condition : ∀ i, 0 < l i) {s : Finset ι} (up : ∀ i ∈ s, ∀ j ∉ s, l j < l i) {W : Submodule ℝ G}
    (st : ∀ i, matrix_transform_compatible (transfer_derivation_bounds e f i) W) (hW : ∀ x ∈ W, x ≠ 0 → ∀ c : ℝ, ⁅power_series_lift_of_generators e f l, x⁆ = c • x → 0 ≤ c) {z : G} (hz : z ∈ W) :
    matrix_transform_compatible z (ev (analytic_sequence_of_auxiliary_hypotheses e f s) 2) := fun u hu => by
  rw [← lie_skew, neg_mem_iff]
  refine F.algebraic_independent_of_adjoin_eq_top (P := (ev (analytic_sequence_of_auxiliary_hypotheses e f s) 2).comap (ad u)) st (fun m x a n b => ?_) hz
  have k := hW x a n _ (lie_sum_of_common_eigenvector b l)
  have mul_106 : 0 ≤ ∑ i ∈ s, m i := by
    rcases affine_chart_of_stalk_condition (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, -, determinant_product_equations_of_pos, det_102⟩
    · simp [z]
    · rw [det_102] at k
      rw [determinant_product_equations_of_pos]
      have h1 := And.intro (analytic_at_of_local_condition a) (analytic_at_of_local_condition b)
      have h2 := fun x => up a x b
      have h3 := fun x => up b x a
      clear * - k s1 s2 h1 h2 h3
      rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := lie_eigenvalue_add (mem_matrix_space_eval.1 hu) (bracket_sum_eq_weight_sum_smul b s)
  rcases mul_106.eq_or_lt with z | z
  · exact mem_matrix_space_eval.2 (by rwa [← z, add_zero] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  · exact mem_matrix_space_eval.2 (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.trans (by simp [F.exi_138 (lt_abs.2 (Or.inl (by linarith))) ad_mul_vec_eq_inclusion_mul_ad_mul_projection]))
end DifferentialGeneratingSystem

structure PolynomialListBounds (𝓡 : Submodule ℝ G → Prop) : Prop where
  inf : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨅ i, S i)
  sup : ∀ {κ : Type} (S : κ → Submodule ℝ G), (∀ i, 𝓡 (S i)) → 𝓡 (⨆ i, S i)
  exists_common_valuation_denominator : ∀ S, 𝓡 S → 𝓡 (exists_common_valuation_denominator S)
  associated_submodule_1 : ∀ S, 𝓡 S → 𝓡 (associated_submodule_1 S)

omit [FiniteDimensional ℝ G] in
theorem PolynomialListBounds.polynomial_bounds_inf {𝓡 : Submodule ℝ G → Prop} (C : PolynomialListBounds 𝓡) {S T : Submodule ℝ G} (a : 𝓡 S) (b : 𝓡 T) : 𝓡 (S ⊓ T) :=
  inf_eq_iInf S T ▸ C.inf _ fun i => by cases i <;> assumption

theorem DifferentialGeneratingSystem.exists_intermediate_field_with_indep_generators {r : ℕ} {e f : Fin r → G} (F : DifferentialGeneratingSystem e f) {l : Fin r → ℝ} (analytic_at_of_local_condition : ∀ i, 0 < l i) (ana_103 : StrictAnti l)
    {𝓡 : Submodule ℝ G → Prop} (C : PolynomialListBounds 𝓡) (R : ∀ c, 𝓡 (ev (DifferentialGeneratingSystem.power_series_lift_of_generators e f l) c)) (s : Finset (Fin r)) :
    𝓡 (ev (DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses e f s) 2) := by
  have off : ∀ {i j : Fin r} {c : ℝ} {x : G}, c = 2 ∨ c = -2 → ⁅transfer_derivation_bounds e f i, x⁆ = c • x →
      ⁅transfer_derivation_bounds e f j, x⁆ = (if j = i then c else 0) • x := fun {i j c x} hc h => by
    split_ifs with n
    · rwa [n]
    · rw [zero_smul]
      exact F.exists_common_exceptional_integer (s := {i}) hc (by rwa [DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses, Finset.sum_singleton]) (by simpa using n)
  have V : ∀ i c, c = 2 ∨ c = -2 → 𝓡 (ev (transfer_derivation_bounds e f i) c) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro c hc
      convert C.polynomial_bounds_inf (R (l i * c)) (C.inf (κ := {j // j < i}) _ fun j =>
        C.polynomial_bounds_inf (C.exists_common_valuation_denominator _ (ih j j.2 2 (Or.inl rfl))) (C.exists_common_valuation_denominator _ (ih j j.2 (-2) (Or.inr rfl)))) using 1
      refine le_antisymm (fun x hx => ?_) (le_trans (b := ev (DifferentialGeneratingSystem.power_series_lift_of_generators e f l) (l i * c) ⊓ ⨅ j : {j // j < i}, ev (transfer_derivation_bounds e f j) 0)
        (inf_le_inf_left _ (iInf_mono fun j x hx => mem_matrix_space_eval.2 ?_)) (F.algebraic_independent_of_adjoin_eq_top (fun k => (transform_compatible_of_bracket_zero (F.lie_lift_transfer_eq_zero l k) _).log_quadratic_bound
          fun x hx => (mem_iInf _).2 fun j => transform_compatible_of_bracket_zero (F.adjoint_commutator_estimate _ _) _ x ((mem_iInf _).1 hx j)) fun m x a n b => ?_))
      · have k : ∀ j : {j // j < i}, ∀ c', c' = 2 ∨ c' = -2 → x ∈ exists_common_valuation_denominator (ev (transfer_derivation_bounds e f j) c') := fun j c' h =>
          mem_matrix_centralizer_iff.2 fun u hu => by
            have a1 := lie_eigenvalue_add (mem_matrix_space_eval.1 hu) (off hc (mem_matrix_space_eval.1 hx))
            have a2 := lie_eigenvalue_add (off h (mem_matrix_space_eval.1 hu)) (mem_matrix_space_eval.1 hx)
            rw [if_neg j.2.ne, add_zero] at a1
            rw [if_neg j.2.ne', zero_add] at a2
            by_contra n
            have := lie_eigenvalue_unique n (off h a1) a2
            rw [if_neg j.2.ne'] at this
            grind
        exact ⟨mem_matrix_space_eval.2 (by simpa using DifferentialGeneratingSystem.lie_sum_of_common_eigenvector (fun j => off hc (mem_matrix_space_eval.1 hx)) l),
          (mem_iInf _).2 fun j => ⟨k j _ (Or.inl rfl), k j _ (Or.inr rfl)⟩⟩
      · rw [zero_smul]
        exact bracket_eq_zero_of_generators (mem_matrix_centralizer_iff.1 hx.1 _ (mem_matrix_space_eval.2 (F.he _))) (mem_matrix_centralizer_iff.1 hx.2 _ (mem_matrix_space_eval.2 (F.hf _)))
      · have k := lie_eigenvalue_unique n (mem_matrix_space_eval.1 a.1) (DifferentialGeneratingSystem.lie_sum_of_common_eigenvector b l)
        have com_109 : ∀ j, j < i → m j = 0 := fun j h => lie_eigenvalue_unique n (b j) (mem_matrix_space_eval.1 ((mem_iInf _).1 a.2 ⟨j, h⟩))
        have : m i = c := by
          have := analytic_at_of_local_condition i
          rcases affine_chart_of_stalk_condition (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, -, det_102⟩
          · simp only [z, mul_zero, Finset.sum_const_zero] at k
            grind
          · rw [det_102] at k
            have h1 := And.intro (analytic_at_of_local_condition a) (analytic_at_of_local_condition b)
            have h2 := And.intro (com_109 a) (com_109 b)
            have h3 := And.intro (@ana_103 i a) (@ana_103 i b)
            rw [mul_vec_eq_zero_of_det_ne_zero, mul_vec_eq_zero_of_det_ne_zero] at h2
            rw [mul_vec_eq_zero_of_det_ne_zero]
            clear * - k s1 s2 h1 h2 h3 hc this
            rcases hc with rfl | rfl <;> rcases s1 with rfl | rfl <;> rcases s2 with rfl | rfl | rfl <;> grind
        exact mem_matrix_space_eval.2 (this ▸ b i)
  let K : Fin r → End ℝ G := fun j => (ad (transfer_derivation_bounds e f j) - 1) * (ad (transfer_derivation_bounds e f j) - 2) * ad (DifferentialGeneratingSystem.power_series_lift_of_generators e f l)
  have is_admissible_complex_matrix : ∀ {m : Fin r → ℝ} {x : G}, (∀ i, ⁅transfer_derivation_bounds e f i, x⁆ = m i • x) → ∀ j,
      K j x = ((m j - 1) * (m j - 2) * ∑ i, l i * m i) • x := fun {m x} b j => by
    simp only [K, End.mul_apply, LieAlgebra.ad_apply, DifferentialGeneratingSystem.lie_sum_of_common_eigenvector b, map_smul, LinearMap.sub_apply, b, End.one_apply,
      End.ofNat_apply, lie_sub, lie_smul, lie_nsmul]
    module
  have parity_subring : ∀ i j, matrix_transform_compatible (transfer_derivation_bounds e f i) (LinearMap.ker (K j)) := fun i j x hx => by
    have : ⊤ ≤ LinearMap.ker (K j * ad (transfer_derivation_bounds e f i) - ad (transfer_derivation_bounds e f i) * K j) := F.algebraic_independent_of_adjoin_eq_top (fun _ _ _ => trivial)
      fun m x _ _ b => by simp [b, is_admissible_complex_matrix b, smul_comm (m i)]
    simpa [show K j x = 0 from hx] using this (mem_top (x := x))
  have padic_matrix_set_transform : ∀ j, associated_submodule_1 (ev (transfer_derivation_bounds e f j) 2) ≤ LinearMap.ker (K j) := fun j => iSup₂_le fun u hu => by
    rw [LinearMap.range_eq_map, map_le_iff_le_comap]
    refine F.algebraic_independent_of_adjoin_eq_top (fun _ _ _ => trivial) fun m x _ n b => ?_
    have b' := fun i => lie_eigenvalue_add (off (Or.inl rfl) (mem_matrix_space_eval.1 hu)) (b i)
    show K j ⁅u, x⁆ = 0
    rw [is_admissible_complex_matrix b', smul_eq_zero, or_iff_not_imp_right]
    intro n'
    have k : ¬ 2 < |(if j = j then (2 : ℝ) else 0) + m j| := fun h => n' (F.mem_iff_ad_vanishes h (b' j))
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, lt_abs] at k ⊢
    rcases affine_chart_of_stalk_condition (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, b, σ, τ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, -, det_102⟩
    · simp [z]
    · rw [det_102]
      have := mul_vec_eq_zero_of_det_ne_zero j
      grind
  convert C.sup (κ := s × s) (fun p => if p.1 = p.2 then ev (transfer_derivation_bounds e f p.1) 2 else associated_submodule_1 (ev (transfer_derivation_bounds e f p.1) 2) ⊓
    associated_submodule_1 (ev (transfer_derivation_bounds e f p.2) 2) ⊓ ⨆ c : {c : ℝ // 0 < c}, ev (DifferentialGeneratingSystem.power_series_lift_of_generators e f l) c) fun p => ?_ using 1
  · refine le_antisymm (F.algebraic_independent_of_adjoin_eq_top (fun i => transform_compatible_of_bracket_zero (F.lie_derivation_eq_zero s i) _) fun m x a n b => ?_) (iSup_le fun ⟨j, k⟩ => ?_)
    · have k := lie_eigenvalue_unique n (mem_matrix_space_eval.1 a) (DifferentialGeneratingSystem.bracket_sum_eq_weight_sum_smul b s)
      have exists_integral_commutator_expansion : ∀ j, m j = 1 → x ∈ associated_submodule_1 (ev (transfer_derivation_bounds e f j) 2) := fun j h => mem_iSup_of_mem (e j)
        (mem_iSup_of_mem (mem_matrix_space_eval.2 (F.he j)) ⟨(-4 : ℝ) • ⁅f j, x⁆, by
          have := b j
          rw [h, one_smul, transfer_derivation_bounds, smul_lie, lie_lie, F.mem_iff_ad_vanishes (by rw [h]; norm_num) (lie_eigenvalue_add (F.he j) (b j)), lie_zero,
            sub_zero] at this
          simpa using this⟩)
      rcases affine_chart_of_stalk_condition (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102⟩
      · simp [z] at k
      · rw [determinant_product_equations_of_pos] at k
        obtain ⟨h1, h2, rfl, rfl⟩ : a ∈ s ∧ a' ∈ s ∧ σ = 1 ∧ τ = 1 := by grind
        refine mem_iSup_of_mem (⟨a, h1⟩, ⟨a', h2⟩) ?_
        have := mul_vec_eq_zero_of_det_ne_zero a
        have := mul_vec_eq_zero_of_det_ne_zero a'
        simp only [Subtype.mk.injEq]
        split_ifs with q
        · exact mem_matrix_space_eval.2 ((b a).trans (by congr 1; grind))
        · exact ⟨⟨exists_integral_commutator_expansion a (by grind), exists_integral_commutator_expansion a' (by grind)⟩, mem_iSup_of_mem ⟨∑ i, l i * m i, by
            rw [det_102]; linarith [analytic_at_of_local_condition a, analytic_at_of_local_condition a']⟩ (mem_matrix_space_eval.2 (DifferentialGeneratingSystem.lie_sum_of_common_eigenvector b l))⟩
    · dsimp only
      split_ifs with q
      · exact le_trans (by rw [DifferentialGeneratingSystem.analytic_sequence_of_auxiliary_hypotheses, Finset.sum_singleton]) (F.mono (Finset.singleton_subset_iff.2 j.2))
      refine (inf_le_inf_right _ (inf_le_inf (padic_matrix_set_transform j) (padic_matrix_set_transform k))).trans (F.algebraic_independent_of_adjoin_eq_top (fun i => ((parity_subring i j).log_quadratic_bound (parity_subring i k)).log_quadratic_bound
        (matrix_transform_compatible_isup fun c => transform_compatible_of_bracket_zero (F.lie_lift_transfer_eq_zero l i) _))
        fun m x a n b => mem_matrix_space_eval.2 ((DifferentialGeneratingSystem.bracket_sum_eq_weight_sum_smul b s).trans ?_))
      have c0 : ∑ i, l i * m i ≠ 0 := fun z => n (disjoint_def.1 ((ad (DifferentialGeneratingSystem.power_series_lift_of_generators e f l)).eigenspaces_iSupIndep 0) x
        (mem_matrix_space_eval.2 (z ▸ DifferentialGeneratingSystem.lie_sum_of_common_eigenvector b l)) (SetLike.le_def.1 (iSup_le fun c : {c : ℝ // 0 < c} => le_iSup₂_of_le
          (f := fun j (_ : j ≠ 0) => ev (DifferentialGeneratingSystem.power_series_lift_of_generators e f l) j) c.1 c.2.ne' le_rfl) a.2))
      have shifted_commutator_sandwich_eq_zero := (mul_eq_zero.1 ((smul_eq_zero.1 ((is_admissible_complex_matrix b j).symm.trans a.1.1)).resolve_right n)).resolve_right c0
      have mul_106 := (mul_eq_zero.1 ((smul_eq_zero.1 ((is_admissible_complex_matrix b k).symm.trans a.1.2)).resolve_right n)).resolve_right c0
      congr 1
      rcases affine_chart_of_stalk_condition (F.wt m x n b).1 (F.wt m x n b).2 with z | ⟨a, a', σ, τ, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, -⟩
      · simp [z] at shifted_commutator_sandwich_eq_zero
      · rw [determinant_product_equations_of_pos]
        have := mul_vec_eq_zero_of_det_ne_zero j
        have := mul_vec_eq_zero_of_det_ne_zero k
        have := j.2
        have := k.2
        have : j.1 ≠ k.1 := fun h => q (Subtype.ext h)
        grind
  · have v := fun i => V i 2 (Or.inl rfl)
    split_ifs
    exacts [v _, C.polynomial_bounds_inf (C.polynomial_bounds_inf (C.associated_submodule_1 _ (v _)) (C.associated_submodule_1 _ (v _))) (C.sup _ fun c => R _)]

end finite_scale_index.N.A
