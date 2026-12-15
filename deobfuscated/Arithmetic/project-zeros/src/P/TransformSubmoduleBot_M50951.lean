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
    A.transform_submodule f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 := by
  rw [Sub.le_iff_pointwise]
  refine ⟨fun h x hx => h (Sub.mem_transform_submodule_iff.2 ⟨x, hx, rfl⟩), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Sub.mem_transform_submodule_iff.1 hy
  exact h x hx

theorem transform_submodule_sup (f : M.admissible_endomorphisms) (A B : M.Sub ι) : (A ⊔ B).transform_submodule f = A.transform_submodule f ⊔ B.transform_submodule f :=
  (Sub.transform_submodule_galois_connection f).l_sup

theorem transform_submodule_bot (f : M.admissible_endomorphisms) : (⊥ : M.Sub ι).transform_submodule f = ⊥ :=
  (Sub.transform_submodule_galois_connection f).l_bot

theorem transform_smul_le (c : R) (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (c • f) ≤ A.transform_submodule f :=
  transform_submodule_le_iff.2 fun x hx => (A.transform_submodule f).1.smul_mem c (Sub.mem_transform_submodule_iff.2 ⟨x, hx, rfl⟩)

theorem transform_submodule_neg (f : M.admissible_endomorphisms) (A : M.Sub ι) : A.transform_submodule (-f) = A.transform_submodule f := by
  refine le_antisymm ?_ (by simpa using transform_smul_le (-1) (-f) A)
  simpa using transform_smul_le (-1) f A

theorem transform_le_of_singletons (f g : M.admissible_endomorphisms) (A : M.Sub ι) :
    A.transform_submodule (f - g) ≤ A.transform_submodule f ⊔ A.transform_submodule g := by
  simpa only [sub_eq_add_neg, transform_submodule_neg] using Sub.transform_add_le_sup f (-g) A

theorem transform_sum_le {J : Type*} {s : Finset J} {f : J → M.admissible_endomorphisms} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.transform_submodule (f j) ≤ B) : A.transform_submodule (∑ j ∈ s, f j) ≤ B := by
  refine Finset.sum_induction f (fun g => A.transform_submodule g ≤ B)
    (fun a b ha hb => (Sub.transform_add_le_sup _ _ _).trans (sup_le ha hb)) ?_ h
  simp [Sub.transform_zero]

theorem transform_mul_le_transform (f g : M.admissible_endomorphisms) :
    (⊤ : M.Sub ι).transform_submodule (f * g) ≤ (⊤ : M.Sub ι).transform_submodule f := by
  rw [Sub.transform_submodule_mul]
  exact Sub.transform_submodule_mono f le_top

theorem transform_top_eq_bot_iff {f : M.admissible_endomorphisms} : (⊤ : M.Sub Unit).transform_submodule f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ Sub.transform_zero _⟩
  have hw : (fun _ : Unit => f.1 w) ∈ ((⊤ : M.Sub Unit).transform_submodule f).1 :=
    Sub.mem_transform_submodule_iff.2 ⟨fun _ => w, by simp, rfl⟩
  rw [h, Sub.bot_val, Submodule.mem_bot] at hw
  exact congrFun hw ()

theorem transform_inverse_cancel (u : M.admissible_endomorphismsˣ) (A : M.Sub ι) : (A.transform_submodule u.1).transform_submodule u⁻¹.1 = A := by
  rw [← Sub.transform_submodule_mul, Units.inv_mul, Sub.transform_submodule_one]

theorem transform_inv_then_transform (u : M.admissible_endomorphismsˣ) (A : M.Sub ι) : (A.transform_submodule u⁻¹.1).transform_submodule u.1 = A := by
  rw [← Sub.transform_submodule_mul, Units.mul_inv, Sub.transform_submodule_one]

theorem mem_idempotent_image_iff_fixed {e : M.admissible_endomorphisms} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).transform_submodule e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨fun hx => ?_, fun h => Sub.mem_transform_submodule_iff.2 ⟨x, by simp, funext h⟩⟩
  obtain ⟨y, -, rfl⟩ := Sub.mem_transform_submodule_iff.1 hx
  exact fun i => LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem mem_projector_image_iff_fixed {e f : M.admissible_endomorphisms} (he : e * e = e) :
    (⊤ : M.Sub Unit).transform_submodule f ≤ (⊤ : M.Sub Unit).transform_submodule e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ transform_mul_le_transform e f⟩
  have hw := h (Sub.mem_transform_submodule_iff.2 ⟨fun _ : Unit => w, by simp, rfl⟩)
  exact (mem_idempotent_image_iff_fixed he).1 hw ()

theorem transform_top_inf {e e' : M.admissible_endomorphisms} (he : e * e = e) (lie_bracket_eq_zero_of_ne : e' * e' = e')
    (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).transform_submodule e ⊓ (⊤ : M.Sub ι).transform_submodule e' = (⊤ : M.Sub ι).transform_submodule (e * e') := by
  refine le_antisymm (Sub.le_iff_pointwise.2 fun x hx => ?_)
    (le_inf (transform_mul_le_transform e e') (by rw [h]; exact transform_mul_le_transform e' e))
  rw [Sub.inf_val, Submodule.mem_inf, mem_idempotent_image_iff_fixed he, mem_idempotent_image_iff_fixed lie_bracket_eq_zero_of_ne] at hx
  exact Sub.mem_transform_submodule_iff.2
    ⟨x, by simp, funext fun i => show e.1 (e'.1 (x i)) = x i by rw [hx.2, hx.1]⟩

theorem idempotent_images_complementary {e : M.admissible_endomorphisms} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).transform_submodule e) ((⊤ : M.Sub ι).transform_submodule (1 - e)) := by
  refine ⟨disjoint_iff_inf_le.2 (Sub.le_iff_pointwise.2 fun x hx => ?_),
    codisjoint_iff_le_sup.2 (Sub.le_iff_pointwise.2 fun x _ => ?_)⟩
  · rw [Sub.inf_val, Submodule.mem_inf, mem_idempotent_image_iff_fixed he,
      mem_idempotent_image_iff_fixed (IsIdempotentElem.one_sub he)] at hx
    rw [Sub.bot_val, Submodule.mem_bot]
    exact funext fun i => by simpa [hx.1 i] using (hx.2 i).symm
  · rw [Sub.val_sup_1]
    exact Submodule.mem_sup.2 ⟨_, Sub.mem_transform_submodule_iff.2 ⟨x, by simp, rfl⟩,
      _, Sub.mem_transform_submodule_iff.2 ⟨x, by simp, rfl⟩, funext fun i => by simp⟩

end Sub
end int_102

namespace Fin_101
open int_102
variable {R : Type} [CommRing R] {M : Fin_101.{u} R} {ι : Type} [Fintype ι]

theorem bounded_ratio_of_endomorphism (f : M.toint_102.admissible_endomorphisms) (S : M.Sub ι) : eta_100 (M := M) (S.transform_submodule f) ≤ eta_100 S := by
  linarith [submodule_measure_eq_image_add_kernel f S, subspace_measure_nonneg_1 (S ⊓ int_102.Sub.transform_submodule_2 f ⊥)]

theorem endomorphism_ratio_bound_of_le (f : M.toint_102.admissible_endomorphisms) {S T : M.Sub ι} (h : T ≤ S) :
    eta_100 (M := M) (S.transform_submodule f) - eta_100 (M := M) (T.transform_submodule f) ≤ eta_100 S - eta_100 T := by
  linarith [submodule_measure_eq_image_add_kernel f S, submodule_measure_eq_image_add_kernel f T,
    subspace_measure_strict_mono.monotone (inf_le_inf_right (int_102.Sub.transform_submodule_2 f ⊥) h)]

theorem transform_i_sup {J : Sort*} (f : M.toint_102.admissible_endomorphisms) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).transform_submodule f = ⨆ j, (A j).transform_submodule f :=
  (int_102.Sub.transform_submodule_galois_connection f).l_iSup

theorem sup_bound_le_add (A B : M.Sub ι) : eta_100 (A ⊔ B) ≤ eta_100 A + eta_100 B := by
  linarith [weight_sup_add_weight_inf A B, subspace_measure_nonneg_1 (A ⊓ B)]

theorem add_of_is_compl {A B : M.Sub Unit} (h : IsCompl A B) : eta_100 A + eta_100 B = M.paired_integrals_eq_diagonal := by
  have := weight_sup_add_weight_inf A B
  rw [h.sup_eq_top, h.inf_eq_bot, bottom_weight_eq_zero, add_zero] at this
  exact this.symm

theorem le_of_eventually_le_sup_vanishing {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => eta_100 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  have hle : eta_100 (A ⊔ B) ≤ eta_100 B := ge_of_tendsto (by simpa using hT.const_add (eta_100 B)) (h.mono
    fun n hn => (subspace_measure_strict_mono.monotone (sup_le hn le_sup_left)).trans (sup_bound_le_add B (T n)))
  exact sup_eq_right.1
    (by_contra fun eva_108 => not_le.2 (subspace_measure_strict_mono (le_sup_right.lt_of_ne' eva_108)) hle)
end Fin_101

end Ari_102
