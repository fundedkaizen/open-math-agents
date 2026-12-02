import OMAReductions.R_mo_363120_R1_H2_R1
import Mathlib

/- Step H1 of mo-363120.R1.H2.R1: a start on the top row, diagonal first move.
The second player answers up, back to the top row and one column to the left. From there the
first player cannot move up (edge) nor right (visited), so he repeats the diagonal move.
Every visited square other than the token is to the right of the token, so the squares the
second player needs are fresh. In the top left corner the first player has no move. -/

namespace OMA.P_mo_363120_R1_H2_R1_H1
open OMA.S_mo_363120

/-- The token is in column `i` just below the top row, the second player is to move. -/
theorem toprun (k : ℕ) : ∀ (i : ℕ) (p : Square k) (V : Finset (Square k)),
    p.1.val = i → p.2.val + 1 = 2 * k → p ∈ V →
    (∀ v ∈ V, v ≠ p → i + 1 ≤ v.1.val) →
    (∃ d ∈ V, d.1.val = i + 1 ∧ d.2.val = 2 * k) → Winning k p V := by
  intro i
  induction i with
  | zero =>
    intro p V hp1 hp2 hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hlt : 2 * k < 2 * k + 1 := by omega
    have hq : ((p.1, ⟨2 * k, hlt⟩) : Square k) ∉ V := by
      intro hqV
      have hne : ((p.1, ⟨2 * k, hlt⟩) : Square k) ≠ p := by
        intro h
        have e2 : 2 * k = p.2.val := by rw [← h]
        omega
      have hb : 0 + 1 ≤ p.1.val := hV (p.1, ⟨2 * k, hlt⟩) hqV hne
      omega
    refine Winning.step (q := (p.1, ⟨2 * k, hlt⟩)) (Or.inr (Or.inl ⟨rfl, by simp; omega⟩)) hq ?_
    intro r hr hrf
    rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have a' : r.1.val + 1 = p.1.val := a
      omega
    · have b' : r.2.val = 2 * k + 1 := b
      have := r.2.isLt
      omega
    · exfalso
      apply hrf
      have a' : r.1.val = p.1.val + 1 := a
      have b' : r.2.val = 2 * k := by rw [b]
      have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [hrd]
      exact Finset.mem_insert_of_mem hdV
  | succ i ih =>
    intro p V hp1 hp2 hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hlt : 2 * k < 2 * k + 1 := by omega
    have hq : ((p.1, ⟨2 * k, hlt⟩) : Square k) ∉ V := by
      intro hqV
      have hne : ((p.1, ⟨2 * k, hlt⟩) : Square k) ≠ p := by
        intro h
        have e2 : 2 * k = p.2.val := by rw [← h]
        omega
      have hb : i + 1 + 1 ≤ p.1.val := hV (p.1, ⟨2 * k, hlt⟩) hqV hne
      omega
    refine Winning.step (q := (p.1, ⟨2 * k, hlt⟩)) (Or.inr (Or.inl ⟨rfl, by simp; omega⟩)) hq ?_
    intro r hr hrf
    rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have a' : r.1.val + 1 = p.1.val := a
      have b' : r.2.val + 1 = 2 * k := b
      refine ih r _ (by omega) b' (Finset.mem_insert_self _ _) ?_ ?_
      · intro v hv hvr
        rcases Finset.mem_insert.mp hv with h | h
        · exact absurd h hvr
        rcases Finset.mem_insert.mp h with h | h
        · subst h
          show i + 1 ≤ p.1.val
          omega
        · by_cases hvp : v = p
          · subst hvp
            omega
          · have hb := hV v h hvp
            omega
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by show p.1.val = i + 1; omega, rfl⟩
    · have b' : r.2.val = 2 * k + 1 := b
      have := r.2.isLt
      omega
    · exfalso
      apply hrf
      have a' : r.1.val = p.1.val + 1 := a
      have b' : r.2.val = 2 * k := by rw [b]
      have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [hrd]
      exact Finset.mem_insert_of_mem hdV

end OMA.P_mo_363120_R1_H2_R1_H1

open OMA.S_mo_363120 OMA.P_mo_363120_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_mo_363120_R1_H2_R1.H1 := by
  intro k start first htop hd1 hd2
  refine toprun k first.1.val first {start, first} rfl (by omega) (by simp) ?_ ?_
  · intro v hv hvf
    rcases Finset.mem_insert.mp hv with h | h
    · subst h
      omega
    · exact absurd (Finset.mem_singleton.mp h) hvf
  · exact ⟨start, by simp, hd1.symm, htop⟩
