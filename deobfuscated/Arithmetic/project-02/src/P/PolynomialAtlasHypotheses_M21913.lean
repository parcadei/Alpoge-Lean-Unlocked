import P.ValuationPowDegreeLeOfTotalDegreeLe_M93737
import P.EtaleSolutionProductRatio_M16477

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2

open Module
open scoped NNReal Classical

structure FiniteFieldFamily (L : Type) [Field L] where
  ι : Type
  [fint : Fintype ι]
  K : ι → Type
  [field : ∀ i, Field (K i)]
  [alg : ∀ i, Algebra L (K i)]
  [has_100 : ∀ i, IsCurveFunctionField L (K i)]
  X : ∀ i, Frame L (K i)
  adj_100 : (Σ i, Place_1 L (K i)) → Σ i, Place_1 L (K i)
  pos : Nonempty ι
  pointwise_refl_eq_1 : ∀ β, adj_100 (adj_100 β) = β
  fin : {β | adj_100 β ≠ β}.Finite
  other : ∀ β, adj_100 β ≠ β → (adj_100 β).1 ≠ β.1

attribute [instance] FiniteFieldFamily.fint FiniteFieldFamily.field FiniteFieldFamily.alg FiniteFieldFamily.has_100

namespace FiniteFieldFamily
variable {L : Type} [Field L] (S : FiniteFieldFamily L)

abbrev n : ℕ := Fintype.card S.ι

def LocalSiegelChart : Prop := ∀ s : Set S.ι, s.Nonempty → (∀ β : Σ i, Place_1 L (S.K i), β.1 ∈ s → (S.adj_100 β).1 ∈ s) → s = Set.univ

abbrev monodromy_comparison_condition : Type := Σ i, Place_1 L (S.K i)

def filtration_data_of_injective_cast : Finset S.monodromy_comparison_condition := S.fin.toFinset

def component_divisor (i : S.ι) : CartierDivisor L (S.K i) := .witt_vector_of_family fun P => if ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast then 1 else 0

def d (i : S.ι) : ℤ := ((S.X i).K + S.component_divisor i).finrank_adjoin_le_card_of_galois_labels

def gen (β : S.monodromy_comparison_condition) : S.K β.1 := (if β ∈ S.filtration_data_of_injective_cast then β.2.exists_bounded_homogeneous_reduction else 1) / (S.X β.1).D β.2.exists_bounded_homogeneous_reduction

def FilteredRationalSection (n : ℤ) (E : ∀ i, CartierDivisor L (S.K i)) : Submodule L (∀ i, S.K i) :=
  .span L {q | (∀ i, q i ∈ (S.X i).R n (n • S.component_divisor i + E i)) ∧ ∀ β ∈ S.filtration_data_of_injective_cast,
    β.2.val (q β.1 * S.gen β ^ n) = (-1) ^ n * (S.adj_100 β).2.val (q (S.adj_100 β).1 * S.gen (S.adj_100 β) ^ n)}

def valuative_submodule_condition : Prop := (∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → prime_matrix_condition_of_siegel_geometry L (S.K i) = 0)) ∧
  ∀ β ∈ S.filtration_data_of_injective_cast, S.d β.1 = 0 ↔ 0 < S.d (S.adj_100 β).1

def level_seven_fiber_relations : Finset S.monodromy_comparison_condition := S.filtration_data_of_injective_cast.filter fun β => 0 < S.d β.1

def nonproportional_of_distinct_unit_residues (β : S.monodromy_comparison_condition) : S.monodromy_comparison_condition :=
  if h : ∃ β' ∈ S.filtration_data_of_injective_cast, β' ≠ β ∧ (S.adj_100 β').1 = (S.adj_100 β).1 then h.choose else β

end FiniteFieldFamily

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

variable (F) in
structure ResidueValuationFamily (S : FiniteFieldFamily L) where
  v : S.ι → Valuation F ℝ≥0
  red : ∀ i, F → S.K i
  z : S.ι → F

variable (Ω F) in
structure AnalyticLocalSection (S : FiniteFieldFamily L) extends ResidueValuationFamily F S where
  sp : Place_1 Ω F → S.monodromy_comparison_condition
  par : S.monodromy_comparison_condition → F

namespace AnalyticLocalSection
variable {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (X : Frame Ω F)

def Over (x : Place_1 Ω F) (β : S.monodromy_comparison_condition) : Prop := M.sp x = β ∨ M.sp x = S.adj_100 β

def Pol_101 (β : S.monodromy_comparison_condition) : Set F := {a | (∀ x, M.Over x β → x.finrank_le_sum_local_contributions 0 a) ∧ M.v β.1 a ≤ 1 ∧ M.v (S.adj_100 β).1 a ≤ 1}

def sum_nat_abs_coeff_le (β : S.monodromy_comparison_condition) : ℝ := eta_100 (M.v (S.adj_100 β).1 (M.par β))

def value_direct_sum_ge_log_card (β : S.monodromy_comparison_condition) : ℝ := M.sum_nat_abs_coeff_le β + M.sum_nat_abs_coeff_le (S.nonproportional_of_distinct_unit_residues β)

def lie_word_functional_of_graph_condition : ℝ := (∑ β ∈ S.filtration_data_of_injective_cast, M.sum_nat_abs_coeff_le β) / 2

def gen (β : S.monodromy_comparison_condition) : F := (if β ∈ S.filtration_data_of_injective_cast then M.par β else 1) / X.D (M.par β)

def complex_differentiable_iff_antilinear_zero (n : ℤ) (i : S.ι) (q : F) : ℝ≥0 := M.v i (q / X.D (M.z i) ^ n)

def cusp_norm_bounds (n : ℤ) (q : F) (i : S.ι) : S.K i := M.red i (q / X.D (M.z i) ^ n)

def push (E : CartierDivisor Ω F) (i : S.ι) : CartierDivisor L (S.K i) :=
  .witt_vector_of_family fun P => E.sum fun x k => if M.sp x = ⟨i, P⟩ then k else 0

end AnalyticLocalSection

structure CompatibleValuationReductions (b : Valuation Ω ℝ≥0) {S : FiniteFieldFamily L} (M : ResidueValuationFamily F S) : Prop where
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c
  inj : Function.Injective M.v
  residue_reduction_add : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f + f') = M.red i f + M.red i f'
  reduce_prime_pow_mul : ∀ i f f', M.v i f ≤ 1 → M.v i f' ≤ 1 → M.red i (f * f') = M.red i f * M.red i f'
  map_algebra_map_eq_algebra_map_residue : ∀ i c, M.red i (algebraMap Ω F (algebraMap L Ω c)) = algebraMap L (S.K i) c
  ad_mul_vec_eq_zero_map : ∀ i f, M.v i f ≤ 1 → (M.red i f = 0 ↔ M.v i f < 1)
  exists_at_valuation : ∀ i y, ∃ f, M.v i f ≤ 1 ∧ M.red i f = y
  frame : ∀ i, M.v i (M.z i) ≤ 1 ∧ M.red i (M.z i) = (S.X i).x

structure IntegralProjectiveFamily (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) : Prop
    extends CompatibleValuationReductions b M.toResidueValuationFamily where
  group : ∀ i f, ∃ c, M.v i f = b c
  aev_100 : ∀ i (a : Derivation ℤ F F), (∀ c, M.v i (a (algebraMap Ω F c)) ≤ b c) → M.v i (a (M.z i)) ≤ 1 →
    ∀ f, M.v i (a f) ≤ M.v i f
  exists_strip_exp_power : ∀ β, ∃ x, M.Over x β
  value : ∀ β, ∀ a ∈ M.Pol_101 β, β.2.finrank_le_sum_local_contributions 0 (M.red β.1 a) ∧
    ∀ x, M.Over x β → b (x.val a - algebraMap L Ω (β.2.val (M.red β.1 a))) < 1
  lift : ∀ (β : S.monodromy_comparison_condition) y, β.2.finrank_le_sum_local_contributions 0 y → ∃ a ∈ M.Pol_101 β, M.red β.1 a = y ∧
    (β ∈ S.filtration_data_of_injective_cast → M.red (S.adj_100 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.adj_100 β).1 (c' • a) = 1 →
    ∑ᶠ (x) (_ : M.Over x β), x.valuation_pow_degree_le_of_total_degree_le a = β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (c • a)) +
      if β ∈ S.filtration_data_of_injective_cast then (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (M.red (S.adj_100 β).1 (c' • a)) else 0
  par : ∀ β, M.par β ∈ M.Pol_101 β ∧ β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (M.par β)) = 1 ∧
    (β ∈ S.filtration_data_of_injective_cast → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.adj_100 β) = algebraMap Ω F c)
  centre : ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.Pol_101 β, w a ≤ 1
  count : 2 * (prime_matrix_condition_of_siegel_geometry Ω F + S.n) = 2 * ∑ i, prime_matrix_condition_of_siegel_geometry L (S.K i) + S.filtration_data_of_injective_cast.card + 2
  dim : ∀ (s : S.ι → F) (W : Submodule Ω F), s ≠ 0 → Module.Finite Ω W →
    PeriodPairCorrespondence b (fun q => Finset.univ.sup fun i => M.v i (q * s i)) W

def IntegralValuationPresentation (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ c, w (algebraMap Ω F c) = b c ∧ w (z - algebraMap Ω F c) = max 1 (b c)

def frame_valuation (X : Frame Ω F) (n : ℤ) (b : Valuation Ω ℝ≥0) (q : F) : ℝ≥0 :=
  sSup {s | ∃ w z, IntegralValuationPresentation b w z ∧ s = w (q / X.D z ^ n)}

variable (L) in
def delta (X : Frame Ω F) (b : Valuation Ω ℝ≥0) : ℝ :=
  sInf {s | ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily X b M ∧ S.valuative_submodule_condition ∧ s = M.lie_word_functional_of_graph_condition}

structure LocalValuationSizeBounds (X : Frame Ω F) (b : Valuation Ω ℝ≥0) {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (β : S.monodromy_comparison_condition) (η : ℝ)
    (m : Valuation F ℝ≥0) (x y : F) (c : Ω) (A : Subring F) : Prop where
  size : c ≠ 0 ∧ b c < 1 ∧ M.value_direct_sum_ge_log_card β - η ≤ 2 * eta_100 (b c) ∧ 2 * eta_100 (b c) ≤ M.value_direct_sum_ge_log_card β
  mul : x * y = algebraMap Ω F (c ^ 2)
  pow_dvd_of_mem_sup_span : IntegralValuationPresentation b m (x / algebraMap Ω F c)
  le : ∀ a ∈ A, m a ≤ 1
  split : ∀ a ∈ A, ∃ e, b e ≤ 1 ∧ ∃ a' ∈ A, ∃ a'' ∈ A, a = algebraMap Ω F e + x * a' + y * a''
  aev_100 : ∀ f, m (x * X.D f / X.D x) ≤ m f
  exists_kernel_vector_or_bounded_multiplier : ∀ W : Submodule Ω F, Module.Finite Ω W → PeriodPairCorrespondence b m W
  form : ∀ n ≥ (2 : ℤ), ∀ q ∈ X.R n 0, frame_valuation X n b q ≤ 1 → q * (x / X.D x) ^ n ∈ A ∧
    (M.cusp_norm_bounds X n q β.1 ≠ 0 →
      eta_100 (m (q * (x / X.D x) ^ n)) ≤ β.2.valuation_pow_degree_le_of_total_degree_le (M.cusp_norm_bounds X n q β.1 * S.gen β ^ n) * ((M.value_direct_sum_ge_log_card β + η) / 2))

variable (L F) in
structure witt_homogeneous_certificate (t : Ω) where
  N : IterateUpperBound L t
  X : Frame Ω F
  ρ : (Ω ≃ₐ[N.1] Ω) →* (F ≃+* F)
  map_aeval_eq_aeval_map_of_compatible : ∀ γ c, ρ γ (algebraMap Ω F c) = algebraMap Ω F (γ c)
  fix : ∀ γ, ρ γ X.x = X.x
  cont : ∀ f, ∃ N' : IterateUpperBound L t, ∀ γ, (∀ a ∈ N'.1, γ a = a) → ρ γ f = f

namespace witt_homogeneous_certificate
variable {t : Ω} (C : witt_homogeneous_certificate L F t)

def ν (n : ℤ) (b : AbsoluteValueExtensionPoint L t) : F → ℝ≥0 := frame_valuation C.X n b.1

def weighted_witt_matrix_condition (b : AbsoluteValueExtensionPoint L t) {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) : Prop :=
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.TranslatedFrame γ b → ∀ i, ∃ j, ∀ f, M.v j (C.ρ γ f) = M.v i f

def Num_100 (b : AbsoluteValueExtensionPoint L t) : Prop := ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily C.X b.1 M ∧ S.filtration_data_of_injective_cast = ∅ ∧
  ∀ γ : Ω ≃ₐ[C.N.1] Ω, b.TranslatedFrame γ b → ∀ i f, M.v i f ≤ 1 → M.v i (C.ρ γ f - f) < 1

def hat (n : ℤ) (b : AbsoluteValueExtensionPoint L t) : F → ℝ≥0 := affine_relation_bifiltration_transfer b.1 {q | q ∈ C.X.R n 0 ∧ (∀ γ, C.ρ γ q = q) ∧ C.ν n b q ≤ 1}

def differential_anticommutes_with_action : ℝ := mul_volume_ball_le_lintegral_of_circle_average fun b : AbsoluteValueExtensionPoint L t => delta L C.X b.1

def la : ℝ := (weighted_subspace_height (C.ν 2) (C.X.R 2 0) + C.differential_anticommutes_with_action) / 13

def mem_level_three_of_related : ℝ := 12 * C.la - C.differential_anticommutes_with_action

end witt_homogeneous_certificate

def translated_coordinate_estimate (X : Frame Ω F) (a : Derivation ℤ F F) (q : F) : Ω := ∑ᶠ P : Place_1 Ω F, X.exists_residue_specialization P (q * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction)

def CompatibleReductionLift (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) : Prop := ∀ c, a (algebraMap Ω F c) = algebraMap Ω F (d c)

def admissible_valuation_frame (X : Frame Ω F) : Prop :=
  ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, CompatibleReductionLift d a → translated_coordinate_estimate X a q = 0) → q = 0

end w_arith.IntermediateFieldIndependence_2
