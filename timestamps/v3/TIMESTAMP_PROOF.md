# Cryptographic Timestamp Proof — paper_fixed-gate-eqp (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_fixed-gate-eqp (v3)`
- **Proof Package Generated:** `2026-12-23 13:06:12 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b7016e438d60278878350d1c305f9164f7d4cd6c555d578978de9ef5d9a9231a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 13:06:09 UTC** (signed by DigiCert, serial `0xE2C64A620894219DE21F01B7E105D383`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 13:06 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_fixed_gate_eqp_v3.pdf` | 949,082 | `c9958220e44892861ed88189ca77d91e3759bfca876873f197d556524b6d2793` |
| `Goel_fixed_gate_eqp_v3_source.zip` | 62,484 | `0ad92ec6a9a071279ac145c7ce82a23cc3e576fd00ae2820323e06539fba90ef` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b7016e438d60278878350d1c305f9164f7d4cd6c555d578978de9ef5d9a9231a`) at **`2026-12-23 13:06:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_fixed_gate_eqp_v3.pdf.tsr` certifies `Goel_fixed_gate_eqp_v3.pdf` (SHA-256 `c9958220e44892861ed88189ca77d91e3759bfca876873f197d556524b6d2793`) at **`2026-12-23 13:06:09 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b7016e438d60278878350d1c305f9164f7d4cd6c555d578978de9ef5d9a9231a`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_fixed_gate_eqp_v3.pdf.ots` certifies `Goel_fixed_gate_eqp_v3.pdf` (SHA-256 `c9958220e44892861ed88189ca77d91e3759bfca876873f197d556524b6d2793`) — **Pending Bitcoin confirmation — submitted 2026-12-23 13:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25450862
- **GitHub:** https://github.com/david44hello/paper_fixed-gate-eqp/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25450862`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_fixed-gate-eqp/tree/v3`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_fixed-gate-eqp`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_fixed-gate-eqp (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_fixed_gate_eqp_v3.pdf` and `Goel_fixed_gate_eqp_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
