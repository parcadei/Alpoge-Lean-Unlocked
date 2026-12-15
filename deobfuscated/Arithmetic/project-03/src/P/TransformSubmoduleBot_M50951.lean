module

public import P.UniformTestBounds_M18542

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102
universe u

namespace int_102
variable {R : Type} [CommRing R] {M : int_102.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem transform_submodule_le_iff {f : M.admissible_endomorphisms} {A B : M.Sub ι} :
    A.transform_submodule f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem transform_submodule_sup (f : M.admissible_endomorphisms) (A B : M.Sub ι) : (A ⊔ B).transform_submodule f = A.transform_submodule f ⊔ B.transform_submodule f :=
  (transform_submodule_galois_connection f).l_sup

theorem transform_submodule_bot (f : M.admissible_endomorphisms) : (⊥ : M.Sub ι).transform_submodule f = ⊥ := (transform_submodule_galois_connection f).l_bot

theorem transform_smul_le (c : R) (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (c • f) ≤ A.transform_submodule f :=
  transform_submodule_le_iff.2 fun x hx => (A.transform_submodule f).1.smul_mem c ⟨x, hx, rfl⟩

theorem transform_submodule_neg (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (-f) = A.transform_submodule f := by
  have le : ∀ g : M.admissible_endomorphisms, A.transform_submodule (-g) ≤ A.transform_submodule g := fun g => by simpa using transform_smul_le (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem transform_le_of_singletons (f g : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (f - g) ≤ A.transform_submodule f ⊔ A.transform_submodule g := by
  rw [sub_eq_add_neg, ← transform_submodule_neg g]
  exact transform_add_le_sup f (-g) A

theorem transform_sum_le {J : Type*} {s : Finset J} {f : J → M.admissible_endomorphisms} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.transform_submodule (f j) ≤ B) : A.transform_submodule (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.transform_submodule g ≤ B) (fun g g' hg hg' => (transform_add_le_sup g g' A).trans (sup_le hg hg'))
    ((transform_zero A).trans_le bot_le) h

theorem transform_mul_le_transform (f g : M.admissible_endomorphisms) : (⊤ : M.Sub ι).transform_submodule (f * g) ≤ (⊤ : M.Sub ι).transform_submodule f := by
  rw [transform_submodule_mul]
  exact transform_submodule_mono f le_top

theorem transform_top_eq_bot_iff {f : M.admissible_endomorphisms} : (⊤ : M.Sub Unit).transform_submodule f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ transform_zero ⊤⟩
  exact congrFun (mem_bot_of_empty_variables.1 (transform_submodule_le_iff.1 h.le (fun _ => w) trivial)) ()

theorem transform_inverse_cancel (u : M.admissible_endomorphismsˣ) (A : M.Sub ι) : (A.transform_submodule u.1).transform_submodule u⁻¹.1 = A := by
  rw [← transform_submodule_mul, Units.inv_mul, transform_submodule_one]

theorem transform_inv_then_transform (u : M.admissible_endomorphismsˣ) (A : M.Sub ι) : (A.transform_submodule u⁻¹.1).transform_submodule u.1 = A := by
  rw [← transform_submodule_mul, Units.mul_inv, transform_submodule_one]

theorem mem_idempotent_image_iff_fixed {e : M.admissible_endomorphisms} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).transform_submodule e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem mem_projector_image_iff_fixed {e f : M.admissible_endomorphisms} (he : e * e = e) :
    (⊤ : M.Sub Unit).transform_submodule f ≤ (⊤ : M.Sub Unit).transform_submodule e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ transform_mul_le_transform e f⟩
  exact (mem_idempotent_image_iff_fixed he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem transform_top_inf {e e' : M.admissible_endomorphisms} (he : e * e = e) (lie_bracket_eq_zero_of_ne : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).transform_submodule e ⊓ (⊤ : M.Sub ι).transform_submodule e' = (⊤ : M.Sub ι).transform_submodule (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (transform_mul_le_transform e e') (h ▸ transform_mul_le_transform e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(mem_idempotent_image_iff_fixed lie_bracket_eq_zero_of_ne).1 hx.2, (mem_idempotent_image_iff_fixed he).1 hx.1]

theorem idempotent_images_complementary {e : M.admissible_endomorphisms} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).transform_submodule e) ((⊤ : M.Sub ι).transform_submodule (1 - e)) := by
  have lie_bracket_eq_zero_of_ne : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [transform_top_inf he lie_bracket_eq_zero_of_ne.one_sub (by noncomm_ring), lie_bracket_eq_zero_of_ne.mul_one_sub_self, transform_zero]
  · simpa only [add_sub_cancel, transform_submodule_one] using transform_add_le_sup e (1 - e) (⊤ : M.Sub ι)

end Sub
end int_102

namespace Fin_101
open int_102
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι : Type} [Fintype ι]

theorem bounded_ratio_of_endomorphism (f : M.toint_102.admissible_endomorphisms) (S : M.Sub ι) : eta_100 (M := M) (S.transform_submodule f) ≤ eta_100 S := by
  linarith [submodule_measure_eq_image_add_kernel f S, subspace_measure_nonneg_1 (M := M) (S ⊓ Sub.transform_submodule_2 f ⊥)]

theorem endomorphism_ratio_bound_of_le (f : M.toint_102.admissible_endomorphisms) {S T : M.Sub ι} (h : T ≤ S) :
    eta_100 (M := M) (S.transform_submodule f) - eta_100 (M := M) (T.transform_submodule f) ≤ eta_100 S - eta_100 T := by
  linarith [submodule_measure_eq_image_add_kernel f S, submodule_measure_eq_image_add_kernel f T, ratio_multiplier_mono (M := M) (inf_le_inf_right (Sub.transform_submodule_2 f ⊥) h)]

theorem transform_i_sup {J : Sort*} (f : M.toint_102.admissible_endomorphisms) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).transform_submodule f = ⨆ j, (A j).transform_submodule f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.transform_submodule_galois_connection f)

theorem sup_bound_le_add (A B : M.Sub ι) : eta_100 (A ⊔ B) ≤ eta_100 A + eta_100 B := by
  linarith [weight_sup_add_weight_inf A B, subspace_measure_nonneg_1 (A ⊓ B)]

theorem add_of_is_compl {A B : M.Sub Unit} (h : IsCompl A B) : eta_100 A + eta_100 B = M.paired_integrals_eq_diagonal := by
  rw [← weight_sup_add_weight_inf, h.sup_eq_top, h.inf_eq_bot, bottom_weight_eq_zero, add_zero, paired_integrals_eq_diagonal]

theorem le_of_eventually_le_sup_vanishing {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => eta_100 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (eq_of_le_of_rank_ge le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (eta_100 B)) (h.mono fun n hn => ?_)
  exact (ratio_multiplier_mono (sup_le hn le_sup_left)).trans (sup_bound_le_add B (T n))
end Fin_101

end Ari_102
