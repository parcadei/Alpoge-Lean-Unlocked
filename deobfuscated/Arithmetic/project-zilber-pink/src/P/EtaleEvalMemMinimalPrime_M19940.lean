module

public import P.ExistsGramFormOfSmoothCoordinates_M78226

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
open Fin_101 int_102

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c : ℕ}
  {w : SubobjectIntervalQuotient M j c} {s : B → ℕ} {C : FilteredMatrixExpansion w s} {r : ℝ} {Z : MonicPolynomialSystem C.𝕄 r} {a : PeriodicTranslationRepresentation Z.N j}

namespace WittRepresentationCompatibility
variable (ha : WittRepresentationCompatibility C Z a)
include ha

theorem etale_eval_mem_minimal_prime {d : B → ℕ} {y : Z.N.toint_102.W} (hy : (fun _ : Unit => y) ∈ (a.G.fg_adjoin_and_is_transcendence_basis {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.fg_adjoin_and_is_transcendence_basis {h | period_index_transform I h = d}).1 := by
  rw [← (power_series_sub_mem a.G).1 hy, MonodromySubspaceConditions.frame_matrix_singleton, ha.parabolic_conjugation_integrality, period_transform_apply]
  exact frame_coordinate_mem_1 w.G _ _

theorem singleton_le_lift_box {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.fg_adjoin_and_is_transcendence_basis {d} ≤ Z.lift (w.G.fg_adjoin_and_is_transcendence_basis {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := by
  intro y hy
  refine (Z.mem_lift _ y).2 fun I =>
    w.G.span_mono_of_nonzero_mem (fun h (hh : period_index_transform I h = d) _ => ?_) (ha.etale_eval_mem_minimal_prime (y := y ()) hy I)
  subst hh
  exact fun β => ⟨(period_index_bounds I h β).1, (period_index_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem lift_le_scaled_window {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.fg_adjoin_and_is_transcendence_basis H) ≤
    a.G.fg_adjoin_and_is_transcendence_basis {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := by
  intro y hy
  refine mem_adjoin_of_vanishing_projections a.G (v := y ()) fun d hd => Z.inj ?_
  rw [ha.parabolic_conjugation_integrality, map_zero]
  funext I
  have hI := (power_series_sub_mem w.G).1 ((Z.mem_lift _ y).1 hy I)
  have e : {h | period_index_transform I h = d} ∩ H = ∅ := Set.subset_empty_iff.1 fun h ⟨(hh : period_index_transform I h = d), hH⟩ =>
    hd ⟨h, hH, fun β => hh ▸ ⟨(period_index_bounds I h β).1,
      (period_index_bounds I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [period_transform_apply, ← hI, frame_projection_comp_eq_intersection, e, frame_matrix_empty]
  rfl

theorem move (ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (d : B → ℕ) : (a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components a.T ε) ≤
    Z.lift ((w.G.fg_adjoin_and_is_transcendence_basis {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).transform_submodule (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  refine (Z.mem_lift _ _).2 fun k => ⟨_, polarized_coordinate_mem w.G
    (x := fun I => (w.U ε)⁻¹.1.1 (Z.rep ((complex_coordinate_components a.T ε).1 (y ())) I)) (fun ξ => ?_) k,
    funext fun _ => LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _⟩
  rw [witt_evaluation_map, ha.val]
  refine map_coordinate_mem w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
    (witt_period_eval_mem (fun I => w.G.span_mono_of_nonzero_mem (s' := {h | ∀ β, h β * p ^ j β ≤ d β})
      (fun h (hh : period_index_transform I h = d) _ β => hh ▸ (period_index_bounds I h β).1)
      (ha.etale_eval_mem_minimal_prime (y := y ()) hy I)) _)
  obtain ⟨β, hβ⟩ := not_forall.1 hh'
  refine w.automorphy_factor_action ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (?_ : (h β + c) * p ^ j β < _))
  have := hh β
  rw [add_mul]; omega
end WittRepresentationCompatibility

end Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
