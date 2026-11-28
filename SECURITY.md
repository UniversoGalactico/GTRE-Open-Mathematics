# Security and privacy

The local mathematical utilities use no external APIs, network requests, secrets or subprocesses. The optional GitHub Actions workflow uses GitHub-hosted actions for checkout and Python setup; it has read-only repository permissions, does not persist checkout credentials, and performs finite verification. Local use does not require CI or a GitHub account.

Do not publish credentials, private data, raw prompts or internal archives in issues. If a future repository exposes credentials, report privately through an authorized maintainer channel and rotate affected credentials; never paste them into an issue. No public reporting channel has yet been configured. For mathematical errors, use the contribution instructions in [CONTRIBUTING.md](CONTRIBUTING.md).

Treat external contributions as untrusted. Inspect code before executing it, prefer isolated environments without secrets or network access, and keep the source history of private repositories outside this distribution. A timeout is not a mathematical counterexample.
