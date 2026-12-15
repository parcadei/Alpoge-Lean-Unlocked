import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace ring_algebra_property

variable {B : Type}

theorem fin_append_apply {m k : ℕ} (x : Fin m → B) (v : Fin k → B) (i : Fin (m + k)) :
    Fin.append x v i = if h : (i : ℕ) < m then x ⟨i, h⟩ else v ⟨i - m, by omega⟩ := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp [Fin.append_left]
  · simp [Fin.append_right]

theorem append_fin_add_flip {m k : ℕ} (x : Fin m → B) (v : Fin k → B) (j : Fin (k + m)) :
    Fin.append x v (finAddFlip j) = Fin.append v x j := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp [finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right]
  · simp [finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]

variable {A : Type} [CommRing A] [CommRing B] [Algebra A B]

theorem exists_append_coordinates (hM : place_absolute_value_condition_2) {δ : Derivation A B B} {n : ℕ} {x : Fin (n + 1) → B}
    (hx : exists_presentation_compatible_with_derivation x δ) : ∀ (k : ℕ) (v : Fin k → B) (N : ℕ) (h : N + 1 = (n + 1) + k),
      exists_presentation_compatible_with_derivation (fun i : Fin (N + 1) => Fin.append x v (i.cast h)) δ := by
  intro k
  induction k with
  | zero =>
    intro v N h
    obtain rfl : N = n := by omega
    convert hx using 1
    funext i
    simp only [fin_append_apply]
    split_ifs with h'
    · rfl
    · exact absurd i.isLt (by simp at h'; omega)
  | succ k ih =>
    intro v N h
    obtain rfl : N = (n + k) + 1 := by omega
    have hz := hM A B δ (n + k) _ (v (Fin.last k)) (ih (Fin.init v) (n + k) (by omega))
    convert hz using 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, fin_append_apply]
      split_ifs with h'
      · simp at h'
        omega
      · congr 1
        ext
        simp
    · rw [Fin.snoc_castSucc, fin_append_apply, fin_append_apply]
      split_ifs with h' h'' h''
      · rfl
      · simp at h' h''
        omega
      · simp at h' h''
        omega
      · simp only [Fin.init]
        congr 1

end ring_algebra_property

theorem ring_algebra_property : global_condition_1 := by
  intro _ blo_104 hS hM hP A B _ _ _
  refine ⟨fun n P => blo_104 A B n P, ?_⟩
  rintro δ δ' ⟨n, P, hP1⟩ ⟨m, Q, h_loc_3705⟩
  have hx : exists_presentation_compatible_with_derivation P.val δ := ⟨P, rfl, hP1⟩
  have hy : exists_presentation_compatible_with_derivation Q.val δ' := ⟨Q, rfl, h_loc_3705⟩
  have h1 : n + m + 1 + 1 = (n + 1) + (m + 1) := by omega
  have h2 : n + m + 1 + 1 = (m + 1) + (n + 1) := by omega
  have hz := ring_algebra_property.exists_append_coordinates hM hx (m + 1) Q.val (n + m + 1) h1
  have hw := ring_algebra_property.exists_append_coordinates hM hy (n + 1) P.val (n + m + 1) h2
  let e : Equiv.Perm (Fin (n + m + 1 + 1)) :=
    (finCongr h2).trans (finAddFlip.trans (finCongr h1.symm))
  have he : (fun i : Fin (n + m + 1 + 1) => Fin.append P.val Q.val (i.cast h1)) ∘ e =
      fun i => Fin.append Q.val P.val (i.cast h2) := by
    funext i
    simp only [Function.comp_apply, e, Equiv.trans_apply, finCongr_apply, Fin.cast_cast,
      Fin.cast_eq_self]
    exact ring_algebra_property.append_fin_add_flip _ _ _
  rcases hP A B δ _ _ e hz with h | h
  · rw [he] at h
    exact hS A B δ δ' _ _ h hw
  · rw [he] at h
    obtain ⟨a, ha⟩ := hS A B (-δ) δ' _ _ h hw
    exact ⟨-a, by rw [ha, smul_neg, neg_smul]⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
