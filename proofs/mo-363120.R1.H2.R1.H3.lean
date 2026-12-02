import OMAReductions.R_mo_363120_R1_H2_R1
import Mathlib

/- Step H3 of mo-363120.R1.H2.R1: the start (2, 2) with the diagonal first move, board side at
least five. The second player completes the move to the corner (0, 0). There the first player can
only move up or right; by the symmetry of the board it is enough to treat the move up. The second
player moves up again to (0, 2), and from there he follows the forced route of the starts two
above the diagonal: along that diagonal to the top row, right into the corner, down the right
edge. The squares (2, 2), (1, 1), (0, 0) and (0, 1) are never needed by that route. -/

namespace OMA.P_mo_363120_R1_H2_R1_H3
open OMA.S_mo_363120

/-- Phase 3. The token is in the column before the last, at height `j`; second player to move. -/
theorem descent (k : ℕ) : ∀ (j : ℕ) (p : Square k) (V : Finset (Square k)),
    p.1.val + 1 = 2 * k → p.2.val = j → p ∈ V →
    (∀ v ∈ V, v ≠ p → v.1.val + 2 ≤ 2 * k ∨ j + 1 ≤ v.2.val) →
    (∃ d ∈ V, d.1.val = 2 * k ∧ d.2.val = j + 1) → Winning k p V := by
  intro j
  induction j with
  | zero =>
    intro p V hp1 hp2 hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hlt : 2 * k < 2 * k + 1 := by omega
    have hq : ((⟨2 * k, hlt⟩, p.2) : Square k) ∉ V := by
      intro hqV
      have hne : ((⟨2 * k, hlt⟩, p.2) : Square k) ≠ p := by
        intro h
        have e1 : 2 * k = p.1.val := by rw [← h]
        omega
      have hb : 2 * k + 2 ≤ 2 * k ∨ 0 + 1 ≤ p.2.val := hV _ hqV hne
      omega
    refine Winning.step (q := (⟨2 * k, hlt⟩, p.2)) (Or.inr (Or.inr ⟨by simp; omega, rfl⟩)) hq ?_
    intro r hr hrf
    rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have b' : r.2.val + 1 = p.2.val := b
      omega
    · exfalso
      apply hrf
      have a' : r.1.val = 2 * k := by rw [a]
      have b' : r.2.val = p.2.val + 1 := b
      have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [hrd]
      exact Finset.mem_insert_of_mem hdV
    · have a' : r.1.val = 2 * k + 1 := a
      have := r.1.isLt
      omega
  | succ j ih =>
    intro p V hp1 hp2 hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hlt : 2 * k < 2 * k + 1 := by omega
    have hq : ((⟨2 * k, hlt⟩, p.2) : Square k) ∉ V := by
      intro hqV
      have hne : ((⟨2 * k, hlt⟩, p.2) : Square k) ≠ p := by
        intro h
        have e1 : 2 * k = p.1.val := by rw [← h]
        omega
      have hb : 2 * k + 2 ≤ 2 * k ∨ j + 1 + 1 ≤ p.2.val := hV _ hqV hne
      omega
    refine Winning.step (q := (⟨2 * k, hlt⟩, p.2)) (Or.inr (Or.inr ⟨by simp; omega, rfl⟩)) hq ?_
    intro r hr hrf
    rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have a' : r.1.val + 1 = 2 * k := a
      have b' : r.2.val + 1 = p.2.val := b
      refine ih r _ a' (by omega) (Finset.mem_insert_self _ _) ?_ ?_
      · intro v hv hvr
        rcases Finset.mem_insert.mp hv with h | h
        · exact absurd h hvr
        rcases Finset.mem_insert.mp h with h | h
        · subst h
          right
          show j + 1 ≤ p.2.val
          omega
        · by_cases hvp : v = p
          · subst hvp
            right
            omega
          · have hb := hV v h hvp
            omega
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, by show p.2.val = j + 1; omega⟩
    · exfalso
      apply hrf
      have a' : r.1.val = 2 * k := by rw [a]
      have b' : r.2.val = p.2.val + 1 := b
      have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [hrd]
      exact Finset.mem_insert_of_mem hdV
    · have a' : r.1.val = 2 * k + 1 := a
      have := r.1.isLt
      omega

/-- Phase 2. The token is on the top row next to the corner; second player to move. -/
theorem corner (k : ℕ) (p : Square k) (V : Finset (Square k))
    (hp1 : p.1.val + 1 = 2 * k) (hp2 : p.2.val = 2 * k) (hpV : p ∈ V)
    (hV : ∀ v ∈ V, v ≠ p → v.1.val + 2 ≤ 2 * k) : Winning k p V := by
  have hlt : 2 * k < 2 * k + 1 := by omega
  have hq : ((⟨2 * k, hlt⟩, p.2) : Square k) ∉ V := by
    intro hqV
    have hne : ((⟨2 * k, hlt⟩, p.2) : Square k) ≠ p := by
      intro h
      have e1 : 2 * k = p.1.val := by rw [← h]
      omega
    have hb : 2 * k + 2 ≤ 2 * k := hV _ hqV hne
    omega
  refine Winning.step (q := (⟨2 * k, hlt⟩, p.2)) (Or.inr (Or.inr ⟨by simp; omega, rfl⟩)) hq ?_
  intro r hr hrf
  rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have a' : r.1.val + 1 = 2 * k := a
    have b' : r.2.val + 1 = p.2.val := b
    refine descent k (2 * k - 1) r _ a' (by omega) (Finset.mem_insert_self _ _) ?_ ?_
    · intro v hv hvr
      rcases Finset.mem_insert.mp hv with h | h
      · exact absurd h hvr
      rcases Finset.mem_insert.mp h with h | h
      · subst h
        right
        show 2 * k - 1 + 1 ≤ p.2.val
        omega
      · by_cases hvp : v = p
        · subst hvp
          right
          omega
        · left
          exact hV v h hvp
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, by show p.2.val = 2 * k - 1 + 1; omega⟩
  · have b' : r.2.val = p.2.val + 1 := b
    have := r.2.isLt
    omega
  · have a' : r.1.val = 2 * k + 1 := a
    have := r.1.isLt
    omega

/-- Phase 1. The token is on a side square of the position `(j, j + 2)`; second player to move. -/
theorem nerun (k : ℕ) : ∀ (m j : ℕ), j + 2 + m = 2 * k → ∀ (p : Square k) (V : Finset (Square k)),
    ((p.1.val = j ∧ p.2.val = j + 3) ∨ (p.1.val = j + 1 ∧ p.2.val = j + 2)) → p ∈ V →
    (∀ v ∈ V, v ≠ p → (v.1.val ≤ j ∨ v.2.val ≤ v.1.val) ∧ v.1.val + 2 ≤ 2 * k) →
    (∃ d ∈ V, d.1.val = j ∧ d.2.val = j + 2) → Winning k p V := by
  intro m
  induction m with
  | zero =>
    intro j hj p V hside hpV hV _
    have h2 := p.2.isLt
    rcases hside with ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · exact corner k p V (by omega) (by omega) hpV (fun v hv hvp => (hV v hv hvp).2)
  | succ m ih =>
    intro j hj p V hside hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hlt1 : j + 1 < 2 * k + 1 := by omega
    have hlt3 : j + 3 < 2 * k + 1 := by omega
    have hq : ((⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩) : Square k) ∉ V := by
      intro hqV
      have hne : ((⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩) : Square k) ≠ p := by
        intro h
        have e1 : j + 1 = p.1.val := by rw [← h]
        have e2 : j + 3 = p.2.val := by rw [← h]
        omega
      have hb := (hV _ hqV hne).1
      have hb' : j + 1 ≤ j ∨ j + 3 ≤ j + 1 := hb
      omega
    refine Winning.step (q := (⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩)) ?_ hq ?_
    · rcases hside with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inr ⟨by simp [a], Fin.ext (by simp [b])⟩)
      · exact Or.inr (Or.inl ⟨Fin.ext (by simp [a]), by simp [b]⟩)
    · intro r hr hrf
      have key : ∀ v ∈ insert r (insert ((⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩) : Square k) V), v ≠ r →
          (v.1.val ≤ j + 1 ∨ v.2.val ≤ v.1.val) ∧ v.1.val + 2 ≤ 2 * k := by
        intro v hv hvr
        rcases Finset.mem_insert.mp hv with h | h
        · exact absurd h hvr
        rcases Finset.mem_insert.mp h with h | h
        · subst h
          exact ⟨Or.inl (le_refl _), by show j + 1 + 2 ≤ 2 * k; omega⟩
        · by_cases hvp : v = p
          · subst hvp
            rcases hside with ⟨a', b'⟩ | ⟨a', b'⟩
            · exact ⟨Or.inl (by omega), by omega⟩
            · exact ⟨Or.inl (by omega), by omega⟩
          · have hb := hV v h hvp
            exact ⟨by omega, hb.2⟩
      have diag : ∃ d ∈ insert r (insert ((⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩) : Square k) V),
          d.1.val = j + 1 ∧ d.2.val = j + 1 + 2 :=
        ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, rfl⟩
      rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exfalso
        apply hrf
        have a' : r.1.val + 1 = j + 1 := a
        have b' : r.2.val + 1 = j + 3 := b
        have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        rw [hrd]
        exact Finset.mem_insert_of_mem hdV
      · have a' : r.1.val = j + 1 := by rw [a]
        have b' : r.2.val = j + 3 + 1 := b
        exact ih (j + 1) (by omega) r _ (Or.inl ⟨a', by omega⟩) (Finset.mem_insert_self _ _) key diag
      · have a' : r.1.val = j + 1 + 1 := a
        have b' : r.2.val = j + 3 := by rw [b]
        exact ih (j + 1) (by omega) r _ (Or.inr ⟨a', by omega⟩) (Finset.mem_insert_self _ _) key diag

theorem step_swap {k : ℕ} {p q : Square k} (h : Step p q) : Step p.swap q.swap := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

theorem winning_swap {k : ℕ} {p : Square k} {V : Finset (Square k)} (h : Winning k p V) :
    Winning k p.swap (V.image Prod.swap) := by
  induction h with
  | @step p q V move fresh _ ih =>
    refine Winning.step (q := q.swap) (step_swap move) ?_ ?_
    · intro hq
      obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hq
      have hxe : x = q := Prod.swap_injective hxq
      exact fresh (hxe ▸ hx)
    · intro r hr hrf
      have hr' : Step q r.swap := by
        have := step_swap hr
        simpa using this
      have hfresh : r.swap ∉ insert q V := by
        intro hmem
        apply hrf
        rcases Finset.mem_insert.mp hmem with h1 | h1
        · exact Finset.mem_insert.mpr (Or.inl (by rw [← h1, Prod.swap_swap]))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨r.swap, h1, Prod.swap_swap r⟩))
      have hw := ih r.swap hr' hfresh
      simpa [Finset.image_insert] using hw

/-- After the opening: token on (0, 1), visited (2, 2), (1, 1), (0, 0), (0, 1); second player to move. -/
theorem ubranch (k : ℕ) (hk : 2 ≤ k) (s f o u : Square k)
    (hs1 : s.1.val = 2) (hs2 : s.2.val = 2) (hf1 : f.1.val = 1) (hf2 : f.2.val = 1)
    (ho1 : o.1.val = 0) (ho2 : o.2.val = 0) (hu1 : u.1.val = 0) (hu2 : u.2.val = 1) :
    Winning k u (insert u (insert o {s, f})) := by
  have hlt2 : 2 < 2 * k + 1 := by omega
  have hmem : ∀ v ∈ insert u (insert o ({s, f} : Finset (Square k))), v = u ∨ v = o ∨ v = s ∨ v = f := by
    intro v hv
    simpa using hv
  have hq : ((u.1, ⟨2, hlt2⟩) : Square k) ∉ insert u (insert o ({s, f} : Finset (Square k))) := by
    intro hqV
    have e1 : ((u.1, ⟨2, hlt2⟩) : Square k).1.val = 0 := hu1
    have e2 : ((u.1, ⟨2, hlt2⟩) : Square k).2.val = 2 := rfl
    rcases hmem _ hqV with h | h | h | h <;> rw [h] at e1 e2 <;> omega
  refine Winning.step (q := (u.1, ⟨2, hlt2⟩)) (Or.inr (Or.inl ⟨rfl, by simp [hu2]⟩)) hq ?_
  intro r hr hrf
  have key : ∀ v ∈ insert r (insert ((u.1, ⟨2, hlt2⟩) : Square k) (insert u (insert o ({s, f} : Finset (Square k))))),
      v ≠ r → (v.1.val ≤ 0 ∨ v.2.val ≤ v.1.val) ∧ v.1.val + 2 ≤ 2 * k := by
    intro v hv hvr
    rcases Finset.mem_insert.mp hv with h | h
    · exact absurd h hvr
    rcases Finset.mem_insert.mp h with h | h
    · subst h
      exact ⟨Or.inl (by show u.1.val ≤ 0; omega), by show u.1.val + 2 ≤ 2 * k; omega⟩
    · rcases hmem v h with h | h | h | h <;> subst h
      · exact ⟨Or.inl (by omega), by omega⟩
      · exact ⟨Or.inl (by omega), by omega⟩
      · exact ⟨Or.inr (by omega), by omega⟩
      · exact ⟨Or.inr (by omega), by omega⟩
  have diag : ∃ d ∈ insert r (insert ((u.1, ⟨2, hlt2⟩) : Square k) (insert u (insert o ({s, f} : Finset (Square k))))),
      d.1.val = 0 ∧ d.2.val = 0 + 2 :=
    ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hu1, rfl⟩
  rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have a' : r.1.val + 1 = u.1.val := a
    omega
  · have a' : r.1.val = u.1.val := by rw [a]
    have b' : r.2.val = 2 + 1 := b
    exact nerun k (2 * k - 2) 0 (by omega) r _ (Or.inl ⟨by omega, by omega⟩) (Finset.mem_insert_self _ _) key diag
  · have a' : r.1.val = u.1.val + 1 := a
    have b' : r.2.val = 2 := by rw [b]
    exact nerun k (2 * k - 2) 0 (by omega) r _ (Or.inr ⟨by omega, by omega⟩) (Finset.mem_insert_self _ _) key diag

end OMA.P_mo_363120_R1_H2_R1_H3

open OMA.S_mo_363120 OMA.P_mo_363120_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_mo_363120_R1_H2_R1.H3 := by
  intro k start first hk hs1 hs2 hf1 hf2
  have hlt0 : 0 < 2 * k + 1 := by omega
  have hq : ((⟨0, hlt0⟩, ⟨0, hlt0⟩) : Square k) ∉ ({start, first} : Finset (Square k)) := by
    intro hqV
    have e1 : ((⟨0, hlt0⟩, ⟨0, hlt0⟩) : Square k).1.val = 0 := rfl
    rcases Finset.mem_insert.mp hqV with h | h
    · rw [h] at e1; omega
    · rw [Finset.mem_singleton.mp h] at e1; omega
  refine Winning.step (q := (⟨0, hlt0⟩, ⟨0, hlt0⟩)) (Or.inl ⟨by simp [hf1], by simp [hf2]⟩) hq ?_
  intro r hr hrf
  rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have a' : r.1.val + 1 = 0 := a
    omega
  · have a' : r.1.val = 0 := by rw [a]
    have b' : r.2.val = 0 + 1 := b
    exact ubranch k hk start first _ r hs1 hs2 hf1 hf2 rfl rfl a' (by omega)
  · have a' : r.1.val = 0 + 1 := a
    have b' : r.2.val = 0 := by rw [b]
    have hw := ubranch k hk start.swap first.swap ((⟨0, hlt0⟩, ⟨0, hlt0⟩) : Square k).swap r.swap
      hs2 hs1 hf2 hf1 rfl rfl b' (by show r.1.val = 1; omega)
    have hb := winning_swap hw
    simpa [Finset.image_insert] using hb
